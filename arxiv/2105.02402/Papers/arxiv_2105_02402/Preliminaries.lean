module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Du, Deyuan Meng, Mingjun Du,
   "Characterization of Collective Behaviors for Directed Signed Networks", arXiv:2105.02402 (v1),
   https://arxiv.org/abs/2105.02402. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Chain
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Logic.Relation

import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Equiv.Set
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Notations and Preliminaries for Directed Signed Networks

Foundational graph-theoretic and matrix-theoretic concepts for weighted directed signed networks
under standard Lean axioms for `arXiv:2105.02402v1`. Under the in-neighbor convention, `(j, i)`
is a directed edge `j → i` iff `adjWeight i j ≠ 0`, and the signed Laplacian `L` places
`∑ k, |a_{ik}|` on the diagonal and `-a_{ij}` off the diagonal.

## Main declarations

* `Papers.arxiv_2105_02402.IsSignVector`, `Papers.arxiv_2105_02402.gaugeTransforms`:
  `±1`-valued sign vectors and diagonal gauge transformation matrices `D ∈ 𝒟_n`.
* `Papers.arxiv_2105_02402.SignedDigraph`: loopless weighted signed digraphs with `HasEdge`,
  `edgeSet`, `inNeighbors`, `laplacian`, `reindex`, `induce`, and `IsSubgraph`.
* `Papers.arxiv_2105_02402.SignedDigraph.IsStructurallyBalanced`,
  `Papers.arxiv_2105_02402.SignedDigraph.inducedUnsigned`: bipartition structural balance,
  induced unsigned digraph `Ḡ`, and equivalences with sign-vector and gauge transformations.
* `Papers.arxiv_2105_02402.SignedDigraph.IsDirectedPath`, `HasDirectedPath`, `IsDirectedCycle`,
  `cycleWeightProd`, `IsRootedNode`, `IsQuasiStronglyConnected`, `IsStronglyConnected`, and
  rooted-cycle conditions `SatisfiesC1`, `SatisfiesC2`, `SatisfiesC3`.
* `Papers.arxiv_2105_02402.SignedDigraph.IsStructurallyBalancedNode`,
  `Papers.arxiv_2105_02402.lemma2Counterexample`: closed ancestor balance and 4-node witness.
* `Papers.arxiv_2105_02402.SignedDigraph.IsLeader`, `IsFollower`, `leaderSet`, `followerSet`:
  source strongly connected component characterization and leader reachability.
* `Papers.arxiv_2105_02402.finSplitEquiv`, `SignedDigraph.IsStandardRootedSplit`: block
  adjacency and Laplacian decomposition into rooted and non-rooted subgraphs.

## Source correspondence

* Section II-A (`duwen-v11.tex`, lines 161–168): notations and gauge transformations `𝒟_n`.
* Section II-B (`duwen-v11.tex`, lines 170–206, eq. (1)): signed digraphs, Laplacian `L`,
  structural balance, paths, parent nodes `𝒱_j^o`, cycles, connectivity, and block split eq. (1).
* Section II-B (`duwen-v11.tex`, lines 210–252): Lemma 1 conditions C1–C3, Lemma 2 ancestor
  subgraphs `Ĝ_i^o`, Definition 1 (`Ḡ`, `L̄ = D_n L D_n`), external in-neighbors `𝒩_{𝒢_s}`,
  leaders `ℒ`, and followers `ℱ`.

## Formalization Notes

* Lemma 2 (`duwen-v11.tex`, lines 231–237) asserts for an arbitrary signed digraph `𝒢` that `𝒢`
  is structurally balanced iff all ancestor subgraphs `Ĝ_i^o` are balanced. The forward direction
  holds unconditionally (`IsStructurallyBalanced.isStructurallyBalancedNode`), while
  `lemma2Counterexample` (`Fin 4`: `0 → 2 (+1)`, `1 → 2 (+1)`, `0 → 3 (+1)`, `1 → 3 (-1)`) has all
  nodes balanced yet is globally unbalanced; the converse holds under quasi-strong connectivity.
-/

@[expose] public section

namespace Papers.arxiv_2105_02402

open scoped Matrix

/-! ### Sign vectors and diagonal gauge transformations -/

/-- A vector `σ : V → ℝ` is a sign vector if every coordinate is `-1` or `1`. -/
def IsSignVector {V : Type*} (σ : V → ℝ) : Prop := ∀ i, σ i = -1 ∨ σ i = 1

/-- Coordinatewise characterization of `IsSignVector`. -/
@[simp, grind =] theorem isSignVector_iff {V : Type*} {σ : V → ℝ} :
    IsSignVector σ ↔ ∀ i, σ i = -1 ∨ σ i = 1 := Iff.rfl

/-- The constant vector `1` is a sign vector. -/
theorem isSignVector_one {V : Type*} : IsSignVector (fun _ : V ↦ (1 : ℝ)) := fun _ ↦ Or.inr rfl

/-- Negating a sign vector yields a sign vector. -/
theorem isSignVector_neg {V : Type*} {σ : V → ℝ} (hσ : IsSignVector σ) : IsSignVector (-σ) := by
  intro i; rcases hσ i with h | h <;> simp [h]

namespace IsSignVector

/-- Every coordinate of a sign vector multiplied by itself equals `1`. -/
theorem mul_self {V : Type*} {σ : V → ℝ} (hσ : IsSignVector σ) (i : V) : σ i * σ i = 1 := by
  rcases hσ i with h | h <;> norm_num [h]

/-- Every coordinate of a sign vector has absolute value `1`. -/
theorem abs_eq_one {V : Type*} {σ : V → ℝ} (hσ : IsSignVector σ) (i : V) : |σ i| = 1 := by
  rcases hσ i with h | h <;> simp [h]

/-- Every coordinate of a sign vector is nonzero. -/
theorem ne_zero {V : Type*} {σ : V → ℝ} (hσ : IsSignVector σ) (i : V) : σ i ≠ 0 := by
  rcases hσ i with h | h <;> norm_num [h]

/-- Pointwise product of two sign vectors is a sign vector. -/
theorem mul {V : Type*} {σ τ : V → ℝ} (hσ : IsSignVector σ) (hτ : IsSignVector τ) :
    IsSignVector (σ * τ) := by
  intro i; change σ i * τ i = -1 ∨ σ i * τ i = 1
  rcases hσ i with h1 | h1 <;> rcases hτ i with h2 | h2 <;> norm_num [h1, h2]

/-- The diagonal matrix of a sign vector is an involution: `diag(σ) * diag(σ) = 1`. -/
theorem diagonal_mul_self {V : Type*} [Fintype V] [DecidableEq V] {σ : V → ℝ}
    (hσ : IsSignVector σ) : Matrix.diagonal σ * Matrix.diagonal σ = 1 := by
  rw [Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one (n := V) (α := ℝ) using 2; ext i; exact hσ.mul_self i

/-- The diagonal matrix of a sign vector is a unit in the matrix ring. -/
theorem isUnit_diagonal {V : Type*} [Fintype V] [DecidableEq V] {σ : V → ℝ}
    (hσ : IsSignVector σ) : IsUnit (Matrix.diagonal σ) :=
  isUnit_iff_exists_inv.mpr ⟨Matrix.diagonal σ, hσ.diagonal_mul_self⟩

end IsSignVector

/-- Action of a diagonal matrix on the all-ones vector recovers the diagonal vector. -/
theorem diagonal_mulVec_one {V : Type*} [Fintype V] [DecidableEq V] (σ : V → ℝ) :
    Matrix.diagonal σ *ᵥ (fun _ ↦ (1 : ℝ)) = σ := by ext i; simp [Matrix.mulVec_diagonal]

/-- The set `𝒟_n` of diagonal gauge transformation matrices with `±1` diagonal entries. -/
def gaugeTransforms (V : Type*) [DecidableEq V] : Set (Matrix V V ℝ) :=
  {D | ∃ σ : V → ℝ, IsSignVector σ ∧ D = Matrix.diagonal σ}

/-- Membership characterization for `gaugeTransforms`. -/
@[simp, grind =] theorem mem_gaugeTransforms_iff {V : Type*} [DecidableEq V] {D : Matrix V V ℝ} :
    D ∈ gaugeTransforms V ↔ ∃ σ : V → ℝ, IsSignVector σ ∧ D = Matrix.diagonal σ := Iff.rfl

/-- Every gauge transformation matrix is involutive: `D * D = 1`. -/
theorem mul_self_of_mem_gaugeTransforms {V : Type*} [Fintype V] [DecidableEq V]
    {D : Matrix V V ℝ} (hD : D ∈ gaugeTransforms V) : D * D = 1 := by
  rcases hD with ⟨σ, hσ, rfl⟩; exact hσ.diagonal_mul_self

/-! ### Weighted signed digraphs and Laplacian matrices -/

/-- A loopless weighted signed digraph on vertex type `V`. Under the in-neighbor convention,
`adjWeight i j ≠ 0` represents a directed edge `j → i` from `j` to `i`. -/
@[ext] structure SignedDigraph (V : Type*) where
  /-- Adjacency weight matrix `A = [a_{ij}]`. -/
  adjWeight : Matrix V V ℝ
  /-- Absence of self-loops: `a_{ii} = 0` for all `i`. -/
  loopless : ∀ i, adjWeight i i = 0

namespace SignedDigraph

variable {V W : Type*}

/-- Diagonal entries of the adjacency weight matrix vanish. -/
@[simp, grind =] theorem adjWeight_diag (G : SignedDigraph V) (i : V) :
    G.adjWeight i i = 0 := G.loopless i

/-- Directed edge relation: `G.HasEdge j i` holds when `(j, i)` is a directed edge `j → i`,
i.e., `G.adjWeight i j ≠ 0`. -/
def HasEdge (G : SignedDigraph V) (j i : V) : Prop := G.adjWeight i j ≠ 0

/-- Characterization of `HasEdge` in terms of nonzero adjacency weight. -/
theorem hasEdge_iff (G : SignedDigraph V) (j i : V) : G.HasEdge j i ↔ G.adjWeight i j ≠ 0 := Iff.rfl

/-- A loopless signed digraph has no self-edges. -/
@[simp] theorem irrefl_hasEdge (G : SignedDigraph V) (i : V) : ¬ G.HasEdge i i := by simp [HasEdge]

/-- Endpoints of any directed edge are distinct. -/
theorem HasEdge.ne {G : SignedDigraph V} {j i : V} (h : G.HasEdge j i) : j ≠ i := by
  rintro rfl; exact G.irrefl_hasEdge j h

/-- Set of directed edges `ℰ = {(j, i) | G.HasEdge j i}` of `G`. -/
def edgeSet (G : SignedDigraph V) : Set (V × V) := {e | G.HasEdge e.1 e.2}

/-- Membership in `edgeSet` is equivalent to `HasEdge`. -/
@[simp, grind =] theorem mem_edgeSet_iff (G : SignedDigraph V) (e : V × V) :
    e ∈ G.edgeSet ↔ G.HasEdge e.1 e.2 := Iff.rfl

/-- Finite set `𝒩_i` of in-neighbors of node `i`, consisting of all `j` with `j → i`. -/
noncomputable def inNeighbors [Fintype V] (G : SignedDigraph V) (i : V) : Finset V :=
  @Finset.filter V (fun j ↦ G.adjWeight i j ≠ 0) (Classical.decPred _) Finset.univ

/-- Membership in `G.inNeighbors i` is equivalent to `G.adjWeight i j ≠ 0`. -/
@[simp, grind =] theorem mem_inNeighbors_iff [Fintype V] (G : SignedDigraph V) (i j : V) :
    j ∈ G.inNeighbors i ↔ G.adjWeight i j ≠ 0 := by simp [inNeighbors]

/-- Signed Laplacian matrix `L` of `G`, with diagonal entries `∑ k ∈ 𝒩_i, |a_{ik}|` and
off-diagonal entries `-a_{ij}`. -/
noncomputable def laplacian [Fintype V] [DecidableEq V] (G : SignedDigraph V) : Matrix V V ℝ :=
  Matrix.of fun i j ↦
    if i = j then ∑ k ∈ G.inNeighbors i, |G.adjWeight i k| else -G.adjWeight i j

/-- Diagonal entry of `G.laplacian` equals the full row absolute weight sum `∑ k, |a_{ik}|`. -/
@[simp, grind =] theorem laplacian_diag [Fintype V] [DecidableEq V] (G : SignedDigraph V) (i : V) :
    G.laplacian i i = ∑ k : V, |G.adjWeight i k| := by
  simp only [laplacian, Matrix.of_apply, ↓reduceIte]
  refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
  rw [mem_inNeighbors_iff, not_not] at hk; simp [hk]

/-- Off-diagonal entry of `G.laplacian` equals `-G.adjWeight i j`. -/
@[simp, grind =] theorem laplacian_offDiag [Fintype V] [DecidableEq V] (G : SignedDigraph V)
    {i j : V} (hij : i ≠ j) : G.laplacian i j = -G.adjWeight i j := by simp [laplacian, hij]

/-- Predicate that all adjacency weights of `G` are nonnegative (an unsigned network). -/
def IsNonnegUnsigned (G : SignedDigraph V) : Prop := ∀ i j, 0 ≤ G.adjWeight i j

/-- Coordinatewise characterization of `IsNonnegUnsigned`. -/
@[simp, grind =] theorem isNonnegUnsigned_iff (G : SignedDigraph V) :
    G.IsNonnegUnsigned ↔ ∀ i j, 0 ≤ G.adjWeight i j := Iff.rfl

/-- Every row of the Laplacian of a nonnegative unsigned digraph sums to zero. -/
theorem IsNonnegUnsigned.laplacian_row_sum_eq_zero [Fintype V] [DecidableEq V]
    {G : SignedDigraph V} (hG : G.IsNonnegUnsigned) (i : V) : ∑ j : V, G.laplacian i j = 0 := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), laplacian_diag,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [adjWeight_diag, abs_zero, zero_add]
  have hsum : ∑ j ∈ Finset.univ.erase i, G.laplacian i j =
      ∑ j ∈ Finset.univ.erase i, (-G.adjWeight i j) :=
    Finset.sum_congr rfl fun j hj ↦ G.laplacian_offDiag (Finset.ne_of_mem_erase hj).symm
  rw [hsum, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun j _ ↦ by rw [abs_of_nonneg (hG i j), add_neg_cancel]

/-- The all-ones vector lies in the right kernel of an unsigned digraph Laplacian. -/
theorem IsNonnegUnsigned.laplacian_mulVec_one [Fintype V] [DecidableEq V]
    {G : SignedDigraph V} (hG : G.IsNonnegUnsigned) : G.laplacian *ᵥ (fun _ ↦ (1 : ℝ)) = 0 := by
  ext i; simp [Matrix.mulVec, dotProduct, hG.laplacian_row_sum_eq_zero i]

/-- Any constant vector lies in the right kernel of an unsigned digraph Laplacian. -/
theorem IsNonnegUnsigned.laplacian_mulVec_const [Fintype V] [DecidableEq V]
    {G : SignedDigraph V} (hG : G.IsNonnegUnsigned) (c : ℝ) : G.laplacian *ᵥ (fun _ ↦ c) = 0 := by
  have hc : (fun _ : V ↦ c) = c • (fun _ : V ↦ (1 : ℝ)) := by ext; simp
  rw [hc, Matrix.mulVec_smul, hG.laplacian_mulVec_one, smul_zero]

/-! ### Reindexing, induced subgraphs, and general subgraphs -/

/-- Reindex a signed digraph along a bijection `e : W ≃ V`. -/
def reindex (G : SignedDigraph V) (e : W ≃ V) : SignedDigraph W where
  adjWeight := G.adjWeight.submatrix e e
  loopless i := by simp

/-- Adjacency weight entry of `G.reindex e`. -/
@[simp, grind =] theorem reindex_adjWeight (G : SignedDigraph V) (e : W ≃ V) (i j : W) :
    (G.reindex e).adjWeight i j = G.adjWeight (e i) (e j) := rfl

/-- Edge relation of `G.reindex e`. -/
@[simp, grind =] theorem reindex_hasEdge_iff (G : SignedDigraph V) (e : W ≃ V) (j i : W) :
    (G.reindex e).HasEdge j i ↔ G.HasEdge (e j) (e i) := Iff.rfl

/-- Laplacian of a reindexed signed digraph is the submatrix of `G.laplacian` along `e`. -/
@[simp] theorem laplacian_reindex [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (G : SignedDigraph V) (e : W ≃ V) :
    (G.reindex e).laplacian = G.laplacian.submatrix e e := by
  ext i j; by_cases hij : i = j
  · subst hij; simp only [laplacian_diag, Matrix.submatrix_apply, reindex_adjWeight]
    exact Equiv.sum_comp e fun k ↦ |G.adjWeight (e i) k|
  · simp [hij, e.injective.ne hij]

/-- Induced signed subgraph of `G` on a vertex subset `S : Set V`. -/
def induce (G : SignedDigraph V) (S : Set V) : SignedDigraph S where
  adjWeight := G.adjWeight.submatrix Subtype.val Subtype.val
  loopless i := by simp

/-- Adjacency weight entry of `G.induce S`. -/
@[simp, grind =] theorem induce_adjWeight (G : SignedDigraph V) (S : Set V) (i j : S) :
    (G.induce S).adjWeight i j = G.adjWeight i.1 j.1 := rfl

/-- Edge relation on `G.induce S` agrees with `G.HasEdge` on `V`. -/
@[simp, grind =] theorem induce_hasEdge_iff (G : SignedDigraph V) (S : Set V) (j i : S) :
    (G.induce S).HasEdge j i ↔ G.HasEdge j.1 i.1 := Iff.rfl

/-- General subgraph predicate: `Gs` on vertex subset `S ⊆ V` is a subgraph of `G` if every
directed edge of `Gs` is a directed edge of `G` (`𝒱_s ⊆ 𝒱` and `ℰ_s ⊆ ℰ`). -/
def IsSubgraph (G : SignedDigraph V) (S : Set V) (Gs : SignedDigraph S) : Prop :=
  ∀ j i : S, Gs.HasEdge j i → G.HasEdge j.1 i.1

/-- Every induced subgraph `G.induce S` is a subgraph of `G`. -/
theorem isSubgraph_induce (G : SignedDigraph V) (S : Set V) : G.IsSubgraph S (G.induce S) :=
  fun _ _ h ↦ h

/-! ### Structural balance, induced unsigned digraph, and gauge equivalence -/

/-- A signed digraph `G` is structurally balanced if `V` admits a bipartition `V₁ ∪ V₂ = univ`,
`V₁ ∩ V₂ = ∅`, with nonnegative weights within each part and nonpositive weights across parts. -/
def IsStructurallyBalanced (G : SignedDigraph V) : Prop :=
  ∃ V₁ V₂ : Set V, V₁ ∪ V₂ = Set.univ ∧ V₁ ∩ V₂ = ∅ ∧
    (∀ i ∈ V₁, ∀ j ∈ V₁, 0 ≤ G.adjWeight i j) ∧ (∀ i ∈ V₂, ∀ j ∈ V₂, 0 ≤ G.adjWeight i j) ∧
    (∀ i ∈ V₁, ∀ j ∈ V₂, G.adjWeight i j ≤ 0) ∧ (∀ i ∈ V₂, ∀ j ∈ V₁, G.adjWeight i j ≤ 0)

/-- A signed digraph is structurally unbalanced if it is not structurally balanced. -/
def IsStructurallyUnbalanced (G : SignedDigraph V) : Prop := ¬ G.IsStructurallyBalanced

/-- Negation characterization of `IsStructurallyUnbalanced`. -/
@[simp, grind =] theorem isStructurallyUnbalanced_iff (G : SignedDigraph V) :
    G.IsStructurallyUnbalanced ↔ ¬ G.IsStructurallyBalanced := Iff.rfl

/-- Induced unsigned digraph `Ḡ` of `G`, with entrywise absolute weights `ā_{ij} = |a_{ij}|`. -/
def inducedUnsigned (G : SignedDigraph V) : SignedDigraph V where
  adjWeight := Matrix.of fun i j ↦ |G.adjWeight i j|
  loopless i := by simp

/-- Entrywise adjacency weight of `G.inducedUnsigned`. -/
@[simp, grind =] theorem inducedUnsigned_adjWeight (G : SignedDigraph V) (i j : V) :
    G.inducedUnsigned.adjWeight i j = |G.adjWeight i j| := rfl

/-- The induced unsigned digraph `G.inducedUnsigned` has nonnegative weights. -/
theorem isNonnegUnsigned_inducedUnsigned (G : SignedDigraph V) :
    G.inducedUnsigned.IsNonnegUnsigned := fun i j ↦ abs_nonneg (G.adjWeight i j)

/-- `G.inducedUnsigned` has the exact same directed edges as `G`. -/
@[simp, grind =] theorem inducedUnsigned_hasEdge_iff (G : SignedDigraph V) (j i : V) :
    G.inducedUnsigned.HasEdge j i ↔ G.HasEdge j i := by simp [HasEdge]

/-- Diagonal entries of `G.inducedUnsigned.laplacian` and `G.laplacian` agree. -/
theorem inducedUnsigned_laplacian_diag [Fintype V] [DecidableEq V]
    (G : SignedDigraph V) (i : V) : G.inducedUnsigned.laplacian i i = G.laplacian i i := by simp

/-- Structural balance is equivalent to existence of a sign vector `σ : V → {-1, 1}` satisfying
`σ i * a_{ij} * σ j = |a_{ij}|` for all `i, j`. -/
theorem isStructurallyBalanced_iff_exists_signVector (G : SignedDigraph V) :
    G.IsStructurallyBalanced ↔
      ∃ σ : V → ℝ, IsSignVector σ ∧ ∀ i j, σ i * G.adjWeight i j * σ j = |G.adjWeight i j| := by
  classical
  constructor
  · rintro ⟨V₁, V₂, hunion, hinter, h11, h22, h12, h21⟩
    have mem_V2 : ∀ x, x ∉ V₁ → x ∈ V₂ := fun x hx1 ↦
      (by rw [hunion]; trivial : x ∈ V₁ ∪ V₂).resolve_left hx1
    refine ⟨fun i ↦ if i ∈ V₁ then 1 else -1, fun i ↦ by by_cases hi : i ∈ V₁ <;> simp [hi],
      fun i j ↦ ?_⟩
    by_cases hi : i ∈ V₁ <;> by_cases hj : j ∈ V₁
    · simp [hi, hj, abs_of_nonneg (h11 i hi j hj)]
    · simp [hi, hj, abs_of_nonpos (h12 i hi j (mem_V2 j hj))]
    · simp [hi, hj, abs_of_nonpos (h21 i (mem_V2 i hi) j hj)]
    · simp [hi, hj, abs_of_nonneg (h22 i (mem_V2 i hi) j (mem_V2 j hj))]
  · rintro ⟨σ, hσ, hbal⟩
    refine ⟨{i | σ i = 1}, {i | σ i = -1}, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i; simp [(hσ i).symm]
    · ext i
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro h1 h2; linarith
    · intro i hi j hj; have h := hbal i j; rw [Set.mem_ofPred_eq] at hi hj
      have h' : G.adjWeight i j = |G.adjWeight i j| := by rw [hi, hj] at h; linarith
      rw [h']; exact abs_nonneg _
    · intro i hi j hj; have h := hbal i j; rw [Set.mem_ofPred_eq] at hi hj
      have h' : G.adjWeight i j = |G.adjWeight i j| := by rw [hi, hj] at h; linarith
      rw [h']; exact abs_nonneg _
    · intro i hi j hj; have h := hbal i j; rw [Set.mem_ofPred_eq] at hi hj
      rw [hi, hj] at h; linarith [abs_nonneg (G.adjWeight i j)]
    · intro i hi j hj; have h := hbal i j; rw [Set.mem_ofPred_eq] at hi hj
      rw [hi, hj] at h; linarith [abs_nonneg (G.adjWeight i j)]

private theorem diagonal_mul_mul_diagonal_apply [Fintype V] [DecidableEq V]
    (σ τ : V → ℝ) (M : Matrix V V ℝ) (i j : V) :
    (Matrix.diagonal σ * M * Matrix.diagonal τ) i j = σ i * M i j * τ j := by
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Matrix gauge characterization of structural balance on adjacency matrices:
`diag(σ) * A * diag(σ) = Ā`. -/
theorem isStructurallyBalanced_iff_exists_signVector_adjWeight [Fintype V] [DecidableEq V]
    (G : SignedDigraph V) :
    G.IsStructurallyBalanced ↔ ∃ σ : V → ℝ, IsSignVector σ ∧
      Matrix.diagonal σ * G.adjWeight * Matrix.diagonal σ = G.inducedUnsigned.adjWeight := by
  rw [isStructurallyBalanced_iff_exists_signVector]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ by simp [← Matrix.ext_iff]

/-- For a sign vector `σ`, `L̄ = diag(σ) * L * diag(σ)` holds if and only if
`σ i * a_{ij} * σ j = |a_{ij}|` for all `i, j`. -/
theorem inducedUnsigned_laplacian_eq_diagonal_mul_iff [Fintype V] [DecidableEq V]
    (G : SignedDigraph V) {σ : V → ℝ} (hσ : IsSignVector σ) :
    G.inducedUnsigned.laplacian = Matrix.diagonal σ * G.laplacian * Matrix.diagonal σ ↔
      ∀ i j, σ i * G.adjWeight i j * σ j = |G.adjWeight i j| := by
  rw [← Matrix.ext_iff]; constructor
  · intro h i j; by_cases hij : i = j
    · subst hij; simp
    · have hij' := h i j
      rw [diagonal_mul_mul_diagonal_apply, G.laplacian_offDiag hij,
        G.inducedUnsigned.laplacian_offDiag hij, inducedUnsigned_adjWeight] at hij'
      linarith
  · intro h i j; rw [diagonal_mul_mul_diagonal_apply]; by_cases hij : i = j
    · subst hij; rw [inducedUnsigned_laplacian_diag]
      calc G.laplacian i i = G.laplacian i i * (σ i * σ i) := by rw [hσ.mul_self i, mul_one]
        _ = σ i * G.laplacian i i * σ i := by ring
    · rw [G.laplacian_offDiag hij, G.inducedUnsigned.laplacian_offDiag hij,
        inducedUnsigned_adjWeight]
      linarith [h i j]

/-- Structural balance is equivalent to existence of a gauge transformation `D ∈ 𝒟_n` such that
`L̄ = D * L * D`. -/
theorem isStructurallyBalanced_iff_exists_gaugeTransform [Fintype V] [DecidableEq V]
    (G : SignedDigraph V) :
    G.IsStructurallyBalanced ↔
      ∃ D ∈ gaugeTransforms V, G.inducedUnsigned.laplacian = D * G.laplacian * D := by
  rw [isStructurallyBalanced_iff_exists_signVector]
  exact ⟨fun ⟨σ, hσ, hbal⟩ ↦ ⟨Matrix.diagonal σ, ⟨σ, hσ, rfl⟩,
    (G.inducedUnsigned_laplacian_eq_diagonal_mul_iff hσ).mpr hbal⟩,
    fun ⟨_, ⟨σ, hσ, rfl⟩, hL⟩ ↦ ⟨σ, hσ, (G.inducedUnsigned_laplacian_eq_diagonal_mul_iff hσ).mp hL⟩⟩

/-- Inverse gauge conjugation: if `L̄ = diag(σ) * L * diag(σ)` for a sign vector `σ`, then
`L = diag(σ) * L̄ * diag(σ)`. -/
theorem laplacian_eq_diagonal_mul_inducedUnsigned_laplacian [Fintype V] [DecidableEq V]
    {G : SignedDigraph V} {σ : V → ℝ} (hσ : IsSignVector σ)
    (hL : G.inducedUnsigned.laplacian = Matrix.diagonal σ * G.laplacian * Matrix.diagonal σ) :
    G.laplacian = Matrix.diagonal σ * G.inducedUnsigned.laplacian * Matrix.diagonal σ := by
  rw [hL]
  calc G.laplacian = 1 * G.laplacian * 1 := by simp
    _ = (Matrix.diagonal σ * Matrix.diagonal σ) * G.laplacian *
          (Matrix.diagonal σ * Matrix.diagonal σ) := by rw [hσ.diagonal_mul_self]
    _ = Matrix.diagonal σ * (Matrix.diagonal σ * G.laplacian * Matrix.diagonal σ) *
          Matrix.diagonal σ := by simp only [Matrix.mul_assoc]

/-- Any balancing sign vector `σ` lies in the right null space of `G.laplacian`: `L *ᵥ σ = 0`. -/
theorem laplacian_mulVec_signVector_eq_zero [Fintype V] [DecidableEq V]
    {G : SignedDigraph V} {σ : V → ℝ} (hσ : IsSignVector σ)
    (hbal : ∀ i j, σ i * G.adjWeight i j * σ j = |G.adjWeight i j|) : G.laplacian *ᵥ σ = 0 := by
  have hL := laplacian_eq_diagonal_mul_inducedUnsigned_laplacian hσ
    ((G.inducedUnsigned_laplacian_eq_diagonal_mul_iff hσ).mpr hbal)
  have hDσ : Matrix.diagonal σ *ᵥ σ = (fun _ ↦ (1 : ℝ)) := by
    ext i; simp [Matrix.mulVec_diagonal, hσ.mul_self i]
  rw [hL, ← Matrix.mulVec_mulVec, hDσ, ← Matrix.mulVec_mulVec,
    G.isNonnegUnsigned_inducedUnsigned.laplacian_mulVec_one, Matrix.mulVec_zero]

/-- Reindexing preserves structural balance. -/
theorem isStructurallyBalanced_reindex_iff (G : SignedDigraph V) (e : W ≃ V) :
    (G.reindex e).IsStructurallyBalanced ↔ G.IsStructurallyBalanced := by
  simp only [isStructurallyBalanced_iff_exists_signVector, reindex_adjWeight]
  exact ⟨fun ⟨σ, hσ, h⟩ ↦ ⟨σ ∘ e.symm, fun i ↦ hσ (e.symm i),
    fun i j ↦ by simpa using h (e.symm i) (e.symm j)⟩,
    fun ⟨σ, hσ, h⟩ ↦ ⟨σ ∘ e, fun i ↦ hσ (e i), fun i j ↦ h (e i) (e j)⟩⟩

/-! ### Directed paths, walk shortening, and closed ancestor sets -/

/-- A list `p : List V` is a simple directed path from `u` to `w` in `G` if `2 ≤ p.length`, `p`
starts at `u`, ends at `w`, has no duplicate vertices, and consecutive vertices satisfy
`G.HasEdge`. -/
def IsDirectedPath (G : SignedDigraph V) (u w : V) (p : List V) : Prop :=
  2 ≤ p.length ∧ p.head? = some u ∧ p.getLast? = some w ∧ p.Nodup ∧ p.IsChain G.HasEdge

/-- Existence of a directed path from `u` to `w` in `G`. -/
def HasDirectedPath (G : SignedDigraph V) (u w : V) : Prop := ∃ p, G.IsDirectedPath u w p

/-- Initial and terminal nodes of any directed path are distinct. -/
theorem IsDirectedPath.ne {G : SignedDigraph V} {u w : V} {p : List V}
    (hp : G.IsDirectedPath u w p) : u ≠ w := by
  rcases hp with ⟨hlen, hhead, hlast, hnodup, _⟩
  match p with
  | [] | [_] => simp at hlen
  | a :: b :: rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
    rw [List.nodup_cons] at hnodup
    have hne : b :: rest ≠ [] := List.cons_ne_nil b rest
    rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast hne, Option.some.injEq] at hlast
    subst hlast; exact fun heq ↦ hnodup.1 (heq ▸ List.getLast_mem hne)

/-- Initial and terminal nodes of `HasDirectedPath` are distinct. -/
theorem HasDirectedPath.ne {G : SignedDigraph V} {u w : V} (h : G.HasDirectedPath u w) : u ≠ w :=
  let ⟨_, hp⟩ := h; hp.ne

/-- A single directed edge `u → w` yields a directed path `[u, w]`. -/
theorem HasDirectedPath.of_hasEdge {G : SignedDigraph V} {u w : V} (h : G.HasEdge u w) :
    G.HasDirectedPath u w := ⟨[u, w], by simp, rfl, rfl, by simp [h.ne], List.isChain_pair.mpr h⟩

private theorem reflTransGen_of_isChain {R : V → V → Prop} :
    ∀ {p : List V} (hp : p ≠ []), p.IsChain R → Relation.ReflTransGen R (p.head hp) (p.getLast hp)
  | [], hp, _ => absurd rfl hp
  | [_], _, _ => Relation.ReflTransGen.refl
  | _ :: b :: rest, _, hchain => by
    rw [List.isChain_cons_cons] at hchain
    exact Relation.ReflTransGen.head hchain.1
      (reflTransGen_of_isChain (List.cons_ne_nil b rest) hchain.2)

private theorem reflTransGen_getLast_of_mem_isChain {R : V → V → Prop} {p : List V}
    (hp : p ≠ []) (hchain : p.IsChain R) {v : V} (hv : v ∈ p) :
    Relation.ReflTransGen R v (p.getLast hp) := by
  obtain ⟨s, t, rfl⟩ := List.mem_iff_append.mp hv
  rw [List.getLast_append_of_right_ne_nil s (v :: t) (List.cons_ne_nil v t)]
  exact reflTransGen_of_isChain (List.cons_ne_nil v t) (List.isChain_split.mp hchain).2

/-- Walk-shortening equivalence: `u = w` or a simple directed path from `u` to `w` exists if and
only if `w` is reachable from `u` in zero or more directed edges. -/
theorem eq_or_hasDirectedPath_iff_reflTransGen (G : SignedDigraph V) (u w : V) :
    (u = w ∨ G.HasDirectedPath u w) ↔ Relation.ReflTransGen G.HasEdge u w := by
  classical
  constructor
  · rintro (rfl | ⟨p, hlen, hhead, hlast, _, hchain⟩)
    · exact Relation.ReflTransGen.refl
    · have hp : p ≠ [] := fun hnil ↦ by simp [hnil] at hlen
      rw [List.head?_eq_some_head hp, Option.some.injEq] at hhead
      rw [List.getLast?_eq_some_getLast hp, Option.some.injEq] at hlast
      simpa [hhead, hlast] using reflTransGen_of_isChain hp hchain
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact Or.inl rfl
    | @head x y hxy _ ih =>
      rcases ih with rfl | ⟨p, hlen, hhead, hlast, hnodup, hchain⟩
      · exact Or.inr (HasDirectedPath.of_hasEdge hxy)
      · by_cases hmem : x ∈ p
        · obtain ⟨s, t, rfl⟩ := List.mem_iff_append.mp hmem
          have hlast_xt : (x :: t).getLast? = some w := by
            have hne : x :: t ≠ [] := List.cons_ne_nil x t
            rw [List.getLast?_eq_some_getLast (List.append_ne_nil_of_right_ne_nil s hne)] at hlast
            rw [List.getLast?_eq_some_getLast hne,
              ← List.getLast_append_of_right_ne_nil s (x :: t) hne]
            exact hlast
          match t with
          | [] => simp only [List.getLast?_singleton, Option.some.injEq] at hlast_xt
                  exact Or.inl hlast_xt
          | b :: rest =>
            exact Or.inr ⟨x :: b :: rest, by simp, rfl, hlast_xt,
              hnodup.sublist (List.suffix_append s (x :: b :: rest)).sublist,
              (List.isChain_split.mp hchain).2⟩
        · match p with
          | [] => simp at hlen
          | v' :: tl =>
            simp only [List.head?_cons, Option.some.injEq] at hhead; subst hhead
            exact Or.inr ⟨x :: v' :: tl, by simp, rfl, by simpa using hlast,
              List.nodup_cons.mpr ⟨hmem, hnodup⟩, List.isChain_cons_cons.mpr ⟨hxy, hchain⟩⟩

/-- Every simple directed path induces a nonempty chain `Relation.TransGen G.HasEdge u w`. -/
theorem HasDirectedPath.transGen {G : SignedDigraph V} {u w : V} (h : G.HasDirectedPath u w) :
    Relation.TransGen G.HasEdge u w :=
  (Relation.reflTransGen_iff_eq_or_transGen.mp
    ((G.eq_or_hasDirectedPath_iff_reflTransGen u w).mp (Or.inr h))).resolve_left h.ne.symm

/-- Every directed path induces `Relation.ReflTransGen G.HasEdge u w`. -/
theorem HasDirectedPath.reflTransGen {G : SignedDigraph V} {u w : V}
    (h : G.HasDirectedPath u w) : Relation.ReflTransGen G.HasEdge u w :=
  (G.eq_or_hasDirectedPath_iff_reflTransGen u w).mp (Or.inr h)

/-- For distinct vertices `u ≠ w`, `G.HasDirectedPath u w` is equivalent to
`Relation.TransGen G.HasEdge u w`. -/
theorem hasDirectedPath_iff_transGen (G : SignedDigraph V) {u w : V} (huw : u ≠ w) :
    G.HasDirectedPath u w ↔ Relation.TransGen G.HasEdge u w :=
  ⟨HasDirectedPath.transGen, fun htr ↦
    ((G.eq_or_hasDirectedPath_iff_reflTransGen u w).mpr htr.to_reflTransGen).resolve_left huw⟩

/-- Concatenating two directed paths with distinct overall endpoints yields a directed path. -/
theorem HasDirectedPath.trans_of_ne {G : SignedDigraph V} {u v w : V}
    (huv : G.HasDirectedPath u v) (hvw : G.HasDirectedPath v w) (huw : u ≠ w) :
    G.HasDirectedPath u w :=
  (G.hasDirectedPath_iff_transGen huw).mpr (huv.transGen.trans hvw.transGen)

/-- Pushing a directed path in a subgraph `Gs` forward to the ambient graph `G`. -/
theorem IsSubgraph.hasDirectedPath {G : SignedDigraph V} {S : Set V} {Gs : SignedDigraph S}
    (hsub : G.IsSubgraph S Gs) {u w : S} (hp : Gs.HasDirectedPath u w) :
    G.HasDirectedPath u.1 w.1 := by
  rw [G.hasDirectedPath_iff_transGen (Subtype.coe_ne_coe.mpr hp.ne)]
  have step : ∀ {x y : S}, Relation.TransGen Gs.HasEdge x y →
      Relation.TransGen G.HasEdge x.1 y.1 := by
    intro x y htr; induction htr with
    | single hab => exact Relation.TransGen.single (hsub _ _ hab)
    | tail _ hbc ih => exact ih.tail (hsub _ _ hbc)
  exact step hp.transGen

/-- Reindexing transports `HasDirectedPath`. -/
theorem hasDirectedPath_reindex_iff (G : SignedDigraph V) (e : W ≃ V) (u w : W) :
    (G.reindex e).HasDirectedPath u w ↔ G.HasDirectedPath (e u) (e w) := by
  by_cases huw : u = w
  · subst huw; exact ⟨fun h ↦ absurd rfl h.ne, fun h ↦ absurd rfl h.ne⟩
  · rw [(G.reindex e).hasDirectedPath_iff_transGen huw,
      G.hasDirectedPath_iff_transGen (e.injective.ne huw)]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have fwd : ∀ {x y : W}, Relation.TransGen (G.reindex e).HasEdge x y →
          Relation.TransGen G.HasEdge (e x) (e y) := by
        intro x y hxy; induction hxy with
        | single hab => exact Relation.TransGen.single hab
        | tail _ hbc ih => exact ih.tail hbc
      exact fwd h
    · have bwd : ∀ {x y : V}, Relation.TransGen G.HasEdge x y →
          Relation.TransGen (G.reindex e).HasEdge (e.symm x) (e.symm y) := by
        intro x y hxy; induction hxy with
        | single hab => exact Relation.TransGen.single (by simpa using hab)
        | tail _ hbc ih => exact ih.tail (by simpa using hbc)
      simpa using bwd h

/-- Set `𝒱_j^o` of parent nodes of `j`, consisting of all `i` with a directed path `i → ⋯ → j`. -/
def parentNodes (G : SignedDigraph V) (j : V) : Set V := {i | G.HasDirectedPath i j}

/-- Membership in `G.parentNodes j`. -/
@[simp, grind =] theorem mem_parentNodes_iff (G : SignedDigraph V) (j i : V) :
    i ∈ G.parentNodes j ↔ G.HasDirectedPath i j := Iff.rfl

/-- Closed ancestor set `𝒱̂_i^o = 𝒱_i^o ∪ {i}` of node `i`. -/
def closedAncestorNodes (G : SignedDigraph V) (i : V) : Set V := G.parentNodes i ∪ {i}

/-- Every node belongs to its own closed ancestor set. -/
@[simp] theorem self_mem_closedAncestorNodes (G : SignedDigraph V) (i : V) :
    i ∈ G.closedAncestorNodes i := Or.inr rfl

/-- Membership in `G.closedAncestorNodes i` is equivalent to zero-or-more-step reachability to
`i`. -/
theorem mem_closedAncestorNodes_iff_reflTransGen (G : SignedDigraph V) (i u : V) :
    u ∈ G.closedAncestorNodes i ↔ Relation.ReflTransGen G.HasEdge u i := by
  simp only [closedAncestorNodes, Set.mem_union, mem_parentNodes_iff, Set.mem_singleton_iff]
  rw [or_comm, G.eq_or_hasDirectedPath_iff_reflTransGen u i]

/-- `G.closedAncestorNodes i` is closed under incoming directed edges. -/
theorem closedAncestorNodes_mem_of_hasEdge {G : SignedDigraph V} {i u w : V}
    (hu : u ∈ G.closedAncestorNodes i) (hwu : G.HasEdge w u) : w ∈ G.closedAncestorNodes i := by
  rw [mem_closedAncestorNodes_iff_reflTransGen] at hu ⊢
  exact Relation.ReflTransGen.head hwu hu

/-- Transitivity of closed ancestor sets: if `u ∈ 𝒱̂_i^o`, then `𝒱̂_u^o ⊆ 𝒱̂_i^o`. -/
theorem closedAncestorNodes_subset_of_mem {G : SignedDigraph V} {i u : V}
    (hu : u ∈ G.closedAncestorNodes i) : G.closedAncestorNodes u ⊆ G.closedAncestorNodes i := by
  intro w hw; rw [mem_closedAncestorNodes_iff_reflTransGen] at hu hw ⊢; exact hw.trans hu

/-- Any adjacency weight into `u ∈ G.closedAncestorNodes i` from `w ∉ G.closedAncestorNodes i`
is zero. -/
theorem adjWeight_eq_zero_of_mem_closedAncestorNodes_of_notMem {G : SignedDigraph V} {i u w : V}
    (hu : u ∈ G.closedAncestorNodes i) (hw : w ∉ G.closedAncestorNodes i) :
    G.adjWeight u w = 0 := by by_contra hne; exact hw (closedAncestorNodes_mem_of_hasEdge hu hne)

/-! ### Directed cycles and cycle weight signs -/

/-- A list `c : List V` represents a simple directed cycle `k₀ → k₁ → ⋯ → k_{l-1} → k₀` in `G` if
`2 ≤ c.length`, `c` has distinct vertices, consecutive vertices satisfy `G.HasEdge`, and the last
vertex has an edge back to the head vertex. -/
def IsDirectedCycle (G : SignedDigraph V) (c : List V) : Prop :=
  2 ≤ c.length ∧ c.Nodup ∧ c.IsChain G.HasEdge ∧ ∀ h : c ≠ [], G.HasEdge (c.getLast h) (c.head h)

/-- Product `a_{k₁ k₀} a_{k₂ k₁} ⋯ a_{k₀ k_{l-1}}` of adjacency weights along the closed cycle
represented by `c`. -/
def cycleWeightProd (G : SignedDigraph V) : List V → ℝ
  | [] => 1
  | a :: rest => (List.zipWith (fun u v ↦ G.adjWeight v u) (a :: rest) (rest ++ [a])).prod

/-- Formula for `cycleWeightProd` on a nonempty list `a :: rest`. -/
@[simp] theorem cycleWeightProd_cons (G : SignedDigraph V) (a : V) (rest : List V) :
    G.cycleWeightProd (a :: rest) =
      (List.zipWith (fun u v ↦ G.adjWeight v u) (a :: rest) (rest ++ [a])).prod := rfl

/-- Explicit `cycleWeightProd` for a 2-cycle `[u, v]`. -/
theorem cycleWeightProd_pair (G : SignedDigraph V) (u v : V) :
    G.cycleWeightProd [u, v] = G.adjWeight v u * G.adjWeight u v := by simp

private theorem zipWith_adjWeight_prod_ne_zero (G : SignedDigraph V) (first : V) :
    ∀ (curr : V) (rest : List V), (curr :: rest).IsChain G.HasEdge →
      G.HasEdge ((curr :: rest).getLast (List.cons_ne_nil curr rest)) first →
      (List.zipWith (fun u v ↦ G.adjWeight v u) (curr :: rest) (rest ++ [first])).prod ≠ 0
  | _, [], _, hlast => by simpa [HasEdge] using hlast
  | _, next :: tl, hchain, hlast => by
    rw [List.isChain_cons_cons] at hchain
    simp only [List.cons_append, List.zipWith_cons_cons, List.prod_cons]
    exact mul_ne_zero hchain.1
      (zipWith_adjWeight_prod_ne_zero G first next tl hchain.2 (by simpa using hlast))

/-- The weight product along any directed cycle is nonzero. -/
theorem cycleWeightProd_ne_zero_of_isDirectedCycle {G : SignedDigraph V} {c : List V}
    (hc : G.IsDirectedCycle c) : G.cycleWeightProd c ≠ 0 := by
  rcases hc with ⟨hlen, _, hchain, hclose⟩
  match c with
  | [] => simp at hlen
  | a :: rest =>
    exact zipWith_adjWeight_prod_ne_zero G a a rest hchain (hclose (List.cons_ne_nil a rest))

/-- A directed cycle `c` is positive if `G.cycleWeightProd c > 0`. -/
def IsPositiveCycle (G : SignedDigraph V) (c : List V) : Prop :=
  G.IsDirectedCycle c ∧ 0 < G.cycleWeightProd c

/-- A directed cycle `c` is negative if `G.cycleWeightProd c < 0`. -/
def IsNegativeCycle (G : SignedDigraph V) (c : List V) : Prop :=
  G.IsDirectedCycle c ∧ G.cycleWeightProd c < 0

/-- Every directed cycle is either positive or negative. -/
theorem IsDirectedCycle.isPositiveCycle_or_isNegativeCycle {G : SignedDigraph V} {c : List V}
    (hc : G.IsDirectedCycle c) : G.IsPositiveCycle c ∨ G.IsNegativeCycle c :=
  (lt_or_gt_of_ne (cycleWeightProd_ne_zero_of_isDirectedCycle hc)).elim
    (fun h ↦ Or.inr ⟨hc, h⟩) (fun h ↦ Or.inl ⟨hc, h⟩)

/-- For a directed cycle `c`, failing to be positive is equivalent to being negative. -/
theorem IsDirectedCycle.not_isPositiveCycle_iff_isNegativeCycle {G : SignedDigraph V} {c : List V}
    (hc : G.IsDirectedCycle c) : ¬ G.IsPositiveCycle c ↔ G.IsNegativeCycle c :=
  ⟨fun hnot ↦ hc.isPositiveCycle_or_isNegativeCycle.resolve_left hnot,
    by rintro ⟨_, hneg⟩ ⟨_, hpos⟩; linarith⟩

private theorem zipWith_sign_conj_prod (G : SignedDigraph V) {σ : V → ℝ} (hσ : IsSignVector σ)
    (first : V) : ∀ (curr : V) (rest : List V),
      (List.zipWith (fun u v ↦ σ v * G.adjWeight v u * σ u) (curr :: rest) (rest ++ [first])).prod =
        σ first * (List.zipWith (fun u v ↦ G.adjWeight v u) (curr :: rest) (rest ++ [first])).prod *
          σ curr
  | curr, [] => by simp [mul_comm, mul_left_comm]
  | curr, next :: tl => by
    simp only [List.cons_append, List.zipWith_cons_cons, List.prod_cons]
    rw [zipWith_sign_conj_prod G hσ first next tl]
    set P := (List.zipWith (fun u v ↦ G.adjWeight v u) (next :: tl) (tl ++ [first])).prod
    calc σ next * G.adjWeight next curr * σ curr * (σ first * P * σ next)
      _ = (σ next * σ next) * (σ first * (G.adjWeight next curr * P) * σ curr) := by ring
      _ = σ first * (G.adjWeight next curr * P) * σ curr := by rw [hσ.mul_self next, one_mul]

private theorem zipWith_abs_adjWeight_prod_pos (G : SignedDigraph V) (first : V) :
    ∀ (curr : V) (rest : List V), (curr :: rest).IsChain G.HasEdge →
      G.HasEdge ((curr :: rest).getLast (List.cons_ne_nil curr rest)) first →
      0 < (List.zipWith (fun u v ↦ |G.adjWeight v u|) (curr :: rest) (rest ++ [first])).prod
  | _, [], _, hlast => by simpa [HasEdge] using hlast
  | _, next :: tl, hchain, hlast => by
    rw [List.isChain_cons_cons] at hchain
    simp only [List.cons_append, List.zipWith_cons_cons, List.prod_cons]
    exact mul_pos (abs_pos.mpr hchain.1)
      (zipWith_abs_adjWeight_prod_pos G first next tl hchain.2 (by simpa using hlast))

/-- In a structurally balanced signed digraph, every directed cycle is positive. -/
theorem IsStructurallyBalanced.isPositiveCycle {G : SignedDigraph V}
    (hbal : G.IsStructurallyBalanced) {c : List V} (hc : G.IsDirectedCycle c) :
    G.IsPositiveCycle c := by
  refine ⟨hc, ?_⟩
  obtain ⟨σ, hσ, hsign⟩ := G.isStructurallyBalanced_iff_exists_signVector.mp hbal
  rcases hc with ⟨hlen, _, hchain, hclose⟩
  match c with
  | [] => simp at hlen
  | a :: rest =>
    have hpos := zipWith_abs_adjWeight_prod_pos G a a rest hchain (hclose (List.cons_ne_nil a rest))
    have hfun : (fun u v ↦ |G.adjWeight v u|) = (fun u v ↦ σ v * G.adjWeight v u * σ u) := by
      ext u v; exact (hsign v u).symm
    rw [hfun, zipWith_sign_conj_prod G hσ a a rest, ← cycleWeightProd_cons] at hpos
    have hP : σ a * G.cycleWeightProd (a :: rest) * σ a = G.cycleWeightProd (a :: rest) := by
      calc σ a * G.cycleWeightProd (a :: rest) * σ a
        _ = (σ a * σ a) * G.cycleWeightProd (a :: rest) := by ring
        _ = G.cycleWeightProd (a :: rest) := by rw [hσ.mul_self a, one_mul]
    rwa [hP] at hpos

/-! ### Rooted nodes, connectivity, and rooted-cycle conditions C1–C3 -/

/-- Node `i` is a rooted node of `G` if there is a directed path from `i` to every other node. -/
def IsRootedNode (G : SignedDigraph V) (i : V) : Prop := ∀ j, j ≠ i → G.HasDirectedPath i j

/-- A rooted node reaches every node (including itself) via `Relation.ReflTransGen`. -/
theorem IsRootedNode.reflTransGen {G : SignedDigraph V} {i : V}
    (hi : G.IsRootedNode i) (j : V) : Relation.ReflTransGen G.HasEdge i j := by
  by_cases hji : j = i
  · subst hji; exact Relation.ReflTransGen.refl
  · exact (hi j hji).reflTransGen

/-- Characterization of `IsRootedNode` via `Relation.ReflTransGen`. -/
theorem isRootedNode_iff_forall_reflTransGen (G : SignedDigraph V) (i : V) :
    G.IsRootedNode i ↔ ∀ j, Relation.ReflTransGen G.HasEdge i j :=
  ⟨IsRootedNode.reflTransGen, fun h j hji ↦
    ((G.eq_or_hasDirectedPath_iff_reflTransGen i j).mpr (h j)).resolve_left hji.symm⟩

/-- Reindexing transports `IsRootedNode`. -/
theorem isRootedNode_reindex_iff (G : SignedDigraph V) (e : W ≃ V) (i : W) :
    (G.reindex e).IsRootedNode i ↔ G.IsRootedNode (e i) :=
  ⟨fun hi j hje ↦ by
    simpa using (G.hasDirectedPath_reindex_iff e i (e.symm j)).mp
      (hi (e.symm j) fun h ↦ hje (by simp [← h])),
   fun hi j hji ↦ (G.hasDirectedPath_reindex_iff e i j).mpr (hi (e j) (e.injective.ne hji))⟩

/-- Set `𝒱_r` of rooted nodes of `G`. -/
def rootedSet (G : SignedDigraph V) : Set V := {i | G.IsRootedNode i}

/-- Membership in `G.rootedSet`. -/
@[simp, grind =] theorem mem_rootedSet_iff (G : SignedDigraph V) (i : V) :
    i ∈ G.rootedSet ↔ G.IsRootedNode i := Iff.rfl

/-- Set `𝒱_{nr}` of non-rooted nodes of `G`. -/
def nonRootedSet (G : SignedDigraph V) : Set V := {i | ¬ G.IsRootedNode i}

/-- Membership in `G.nonRootedSet`. -/
@[simp, grind =] theorem mem_nonRootedSet_iff (G : SignedDigraph V) (i : V) :
    i ∈ G.nonRootedSet ↔ ¬ G.IsRootedNode i := Iff.rfl

/-- Any node that reaches a rooted node is itself a rooted node. -/
theorem IsRootedNode.of_reflTransGen {G : SignedDigraph V} {i j : V}
    (hi : G.IsRootedNode i) (hji : Relation.ReflTransGen G.HasEdge j i) : G.IsRootedNode j := by
  rw [isRootedNode_iff_forall_reflTransGen]; exact fun k ↦ hji.trans (hi.reflTransGen k)

/-- Incoming edges into `G.rootedSet` originate only in `G.rootedSet`. -/
theorem rootedSet_mem_of_hasEdge {G : SignedDigraph V} {i j : V}
    (hi : i ∈ G.rootedSet) (hji : G.HasEdge j i) : j ∈ G.rootedSet :=
  hi.of_reflTransGen (Relation.ReflTransGen.single hji)

/-- For `i ∈ G.rootedSet` and `j ∈ G.nonRootedSet`, `G.adjWeight i j = 0`. -/
theorem adjWeight_eq_zero_of_mem_rootedSet_of_mem_nonRootedSet {G : SignedDigraph V} {i j : V}
    (hi : i ∈ G.rootedSet) (hj : j ∈ G.nonRootedSet) : G.adjWeight i j = 0 := by
  by_contra hne; exact hj (rootedSet_mem_of_hasEdge hi hne)

/-- A signed digraph is quasi-strongly connected (contains a directed spanning tree) if it has at
least one rooted node. -/
def IsQuasiStronglyConnected (G : SignedDigraph V) : Prop := ∃ i, G.IsRootedNode i

/-- A signed digraph is strongly connected if every node is a rooted node. -/
def IsStronglyConnected (G : SignedDigraph V) : Prop := ∀ i, G.IsRootedNode i

/-- Every nonempty strongly connected signed digraph is quasi-strongly connected. -/
theorem IsStronglyConnected.isQuasiStronglyConnected [Nonempty V] {G : SignedDigraph V}
    (hG : G.IsStronglyConnected) : G.IsQuasiStronglyConnected := ⟨Classical.arbitrary V, hG _⟩

/-- Reindexing preserves `IsQuasiStronglyConnected`. -/
theorem isQuasiStronglyConnected_reindex_iff (G : SignedDigraph V) (e : W ≃ V) :
    (G.reindex e).IsQuasiStronglyConnected ↔ G.IsQuasiStronglyConnected := by
  simp only [IsQuasiStronglyConnected, isRootedNode_reindex_iff]; exact e.exists_congr_right

/-- Reindexing preserves `IsStronglyConnected`. -/
theorem isStronglyConnected_reindex_iff (G : SignedDigraph V) (e : W ≃ V) :
    (G.reindex e).IsStronglyConnected ↔ G.IsStronglyConnected := by
  simp only [IsStronglyConnected, isRootedNode_reindex_iff]; exact e.forall_congr_right

/-- A signed digraph is undirected if its adjacency weight matrix is symmetric (`A = Aᵀ`). -/
def IsUndirected (G : SignedDigraph V) : Prop := G.adjWeight.IsSymm

private theorem lift_reflTransGen_of_backward_closed {G : SignedDigraph V} {S : Set V}
    (hclosed : ∀ ⦃x y : V⦄, y ∈ S → G.HasEdge x y → x ∈ S) {x y : V}
    (hxy : Relation.ReflTransGen G.HasEdge x y) :
    ∀ (hy : y ∈ S), ∃ (hx : x ∈ S),
      Relation.ReflTransGen (G.induce S).HasEdge ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction hxy with
  | refl => exact fun hy ↦ ⟨hy, Relation.ReflTransGen.refl⟩
  | tail _ hbc ih => intro hy; obtain ⟨hx, hp⟩ := ih (hclosed hy hbc); exact ⟨hx, hp.tail hbc⟩

private theorem reflTransGen_induce_of_backward_closed {G : SignedDigraph V} {S : Set V}
    (hclosed : ∀ ⦃x y : V⦄, y ∈ S → G.HasEdge x y → x ∈ S) {u w : S}
    (huw : Relation.ReflTransGen G.HasEdge u.1 w.1) :
    Relation.ReflTransGen (G.induce S).HasEdge u w := by
  obtain ⟨_, hrel⟩ := lift_reflTransGen_of_backward_closed hclosed huw w.2; exact hrel

/-- The induced subgraph `G.induce G.rootedSet` on the set of rooted nodes is strongly connected. -/
theorem isStronglyConnected_induce_rootedSet (G : SignedDigraph V) :
    (G.induce G.rootedSet).IsStronglyConnected := fun u w hwu ↦
  (((G.induce G.rootedSet).eq_or_hasDirectedPath_iff_reflTransGen u w).mpr
    (reflTransGen_induce_of_backward_closed (fun _ _ hy hxy ↦ rootedSet_mem_of_hasEdge hy hxy)
      (u.2.reflTransGen w.1))).resolve_left hwu.symm

/-- In a quasi-strongly connected signed digraph, every non-rooted node is reachable via a
directed path from some rooted node. -/
theorem IsQuasiStronglyConnected.exists_rooted_hasDirectedPath {G : SignedDigraph V}
    (hQSC : G.IsQuasiStronglyConnected) {j : V} (hj : j ∈ G.nonRootedSet) :
    ∃ r ∈ G.rootedSet, G.HasDirectedPath r j :=
  let ⟨r, hr⟩ := hQSC; ⟨r, hr, hr j fun heq ↦ hj (heq ▸ hr)⟩

/-- In a quasi-strongly connected signed digraph, every non-rooted node `j` is reachable inside
`G.induce G.nonRootedSet` from some non-rooted node `u` receiving a direct edge from
`G.rootedSet`. -/
theorem IsQuasiStronglyConnected.exists_edge_from_rooted_and_reflTransGen_nonRooted
    {G : SignedDigraph V} (hQSC : G.IsQuasiStronglyConnected) (j : G.nonRootedSet) :
    ∃ (r : G.rootedSet) (u : G.nonRootedSet),
      G.HasEdge r.1 u.1 ∧ Relation.ReflTransGen (G.induce G.nonRootedSet).HasEdge u j := by
  obtain ⟨r, hr⟩ := hQSC
  have step : ∀ {z : V}, Relation.ReflTransGen G.HasEdge r z → ∀ (hz : z ∈ G.nonRootedSet),
      ∃ (r' : G.rootedSet) (u : G.nonRootedSet),
        G.HasEdge r'.1 u.1 ∧ Relation.ReflTransGen (G.induce G.nonRootedSet).HasEdge u ⟨z, hz⟩ := by
    intro z hrz; induction hrz with
    | refl => exact fun hz ↦ absurd hr hz
    | @tail b c _ hbc ih =>
      intro hc; by_cases hb : G.IsRootedNode b
      · exact ⟨⟨b, hb⟩, ⟨c, hc⟩, hbc, Relation.ReflTransGen.refl⟩
      · obtain ⟨r', u, hru, hub⟩ := ih hb; exact ⟨r', u, hru, hub.tail hbc⟩
  exact step (hr.reflTransGen j.1) j.2

/-- A directed cycle `c` is a rooted cycle if every vertex of `c` is a rooted node of `G`. -/
def IsRootedCycle (G : SignedDigraph V) (c : List V) : Prop :=
  G.IsDirectedCycle c ∧ ∀ u ∈ c, G.IsRootedNode u

/-- Condition C1: `G` has no rooted cycles. -/
def SatisfiesC1 (G : SignedDigraph V) : Prop := ¬ ∃ c, G.IsRootedCycle c

/-- Condition C2: `G` has at least one rooted cycle, and every rooted cycle of `G` is positive. -/
def SatisfiesC2 (G : SignedDigraph V) : Prop :=
  (∃ c, G.IsRootedCycle c) ∧ ∀ c, G.IsRootedCycle c → G.IsPositiveCycle c

/-- Condition C3: `G` has at least one negative rooted cycle. -/
def SatisfiesC3 (G : SignedDigraph V) : Prop := ∃ c, G.IsRootedCycle c ∧ G.IsNegativeCycle c

/-- Disjunction `C1 ∨ C2` holds if and only if every rooted cycle of `G` is positive. -/
theorem satisfiesC1_or_satisfiesC2_iff (G : SignedDigraph V) :
    (G.SatisfiesC1 ∨ G.SatisfiesC2) ↔ ∀ c, G.IsRootedCycle c → G.IsPositiveCycle c := by
  by_cases hex : ∃ c, G.IsRootedCycle c
  · simp [SatisfiesC1, SatisfiesC2, hex]
  · exact ⟨fun _ c hc ↦ absurd ⟨c, hc⟩ hex, fun _ ↦ Or.inl hex⟩

/-- Condition C3 holds if and only if neither C1 nor C2 holds. -/
theorem satisfiesC3_iff_not_satisfiesC1_or_satisfiesC2 (G : SignedDigraph V) :
    G.SatisfiesC3 ↔ ¬ (G.SatisfiesC1 ∨ G.SatisfiesC2) := by
  rw [satisfiesC1_or_satisfiesC2_iff]; push Not
  refine exists_congr fun _ ↦ and_congr_right fun hc ↦ ?_
  exact hc.1.not_isPositiveCycle_iff_isNegativeCycle.symm

/-- Trichotomy: every signed digraph satisfies C1, C2, or C3. -/
theorem satisfiesC1_or_satisfiesC2_or_satisfiesC3 (G : SignedDigraph V) :
    G.SatisfiesC1 ∨ G.SatisfiesC2 ∨ G.SatisfiesC3 := by
  by_cases h12 : G.SatisfiesC1 ∨ G.SatisfiesC2
  · exact h12.elim Or.inl (Or.inr ∘ Or.inl)
  · exact Or.inr (Or.inr (G.satisfiesC3_iff_not_satisfiesC1_or_satisfiesC2.mpr h12))

/-- For a quasi-strongly connected signed digraph `G`, condition C1 (no rooted cycles) holds if
and only if `G` has a unique rooted node. -/
theorem satisfiesC1_iff_existsUnique_isRootedNode {G : SignedDigraph V}
    (hQSC : G.IsQuasiStronglyConnected) : G.SatisfiesC1 ↔ ∃! i, G.IsRootedNode i := by
  constructor
  · intro hC1; obtain ⟨i, hi⟩ := hQSC; refine ⟨i, hi, fun j hj ↦ ?_⟩; by_contra hji
    obtain ⟨p, hlen, hhead, hlast, _, hchain⟩ := hi j hji
    match p with
    | [] | [_] => simp at hlen
    | a :: v :: tl =>
      simp only [List.head?_cons, Option.some.injEq] at hhead; subst a
      rw [List.isChain_cons_cons] at hchain
      have hiv : G.HasEdge i v := hchain.1
      have hne_vt : v :: tl ≠ [] := List.cons_ne_nil v tl
      rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast hne_vt,
        Option.some.injEq] at hlast
      have hvj : Relation.ReflTransGen G.HasEdge v j := by
        rw [← hlast]; exact reflTransGen_of_isChain hne_vt hchain.2
      obtain ⟨q, hqlen, hqhead, hqlast, hqnodup, hqchain⟩ :=
        ((G.eq_or_hasDirectedPath_iff_reflTransGen v i).mpr
          (hvj.trans (hj.reflTransGen i))).resolve_left hiv.ne.symm
      have hqne : q ≠ [] := fun hnil ↦ by simp [hnil] at hqlen
      rw [List.head?_eq_some_head hqne, Option.some.injEq] at hqhead
      rw [List.getLast?_eq_some_getLast hqne, Option.some.injEq] at hqlast
      refine hC1 ⟨q, ⟨hqlen, hqnodup, hqchain, fun _ ↦ by simpa [hqhead, hqlast] using hiv⟩,
        fun u hu ↦ hi.of_reflTransGen ?_⟩
      rw [← hqlast]; exact reflTransGen_getLast_of_mem_isChain hqne hqchain hu
  · rintro ⟨i, _, huniq⟩ ⟨c, ⟨hlen, hnodup, _, _⟩, hroots⟩
    match c with
    | [] | [_] => simp at hlen
    | a :: b :: _ =>
      rw [List.nodup_cons] at hnodup
      exact hnodup.1 (by simp [huniq a (hroots a (by simp)), huniq b (hroots b (by simp))])

/-! ### Structurally balanced nodes, hereditary properties, and 4-node counterexample -/

/-- Closed ancestor subgraph `Ĝ_i^o = G.induce (G.closedAncestorNodes i)` of node `i`. -/
def ancestorSubgraph (G : SignedDigraph V) (i : V) : SignedDigraph (G.closedAncestorNodes i) :=
  G.induce (G.closedAncestorNodes i)

/-- Node `i` is a structurally balanced node if its closed ancestor subgraph `Ĝ_i^o` is
structurally balanced. -/
def IsStructurallyBalancedNode (G : SignedDigraph V) (i : V) : Prop :=
  (G.ancestorSubgraph i).IsStructurallyBalanced

/-- Node `i` is a structurally unbalanced node if it is not a structurally balanced node. -/
def IsStructurallyUnbalancedNode (G : SignedDigraph V) (i : V) : Prop :=
  ¬ G.IsStructurallyBalancedNode i

/-- Negation characterization of `IsStructurallyUnbalancedNode`. -/
@[simp, grind =] theorem isStructurallyUnbalancedNode_iff (G : SignedDigraph V) (i : V) :
    G.IsStructurallyUnbalancedNode i ↔ ¬ G.IsStructurallyBalancedNode i := Iff.rfl

/-- Structural balance is hereditary under induced subgraphs. -/
theorem IsStructurallyBalanced.induce {G : SignedDigraph V} (hG : G.IsStructurallyBalanced)
    (S : Set V) : (G.induce S).IsStructurallyBalanced := by
  rw [isStructurallyBalanced_iff_exists_signVector] at hG ⊢; obtain ⟨σ, hσ, hbal⟩ := hG
  exact ⟨σ ∘ Subtype.val, fun i ↦ hσ i.1, fun i j ↦ hbal i.1 j.1⟩

/-- Every node of a structurally balanced signed digraph is a structurally balanced node. -/
theorem IsStructurallyBalanced.isStructurallyBalancedNode {G : SignedDigraph V}
    (hG : G.IsStructurallyBalanced) (i : V) : G.IsStructurallyBalancedNode i :=
  hG.induce (G.closedAncestorNodes i)

/-- If a signed digraph has at least one structurally unbalanced node, then the signed digraph is
structurally unbalanced. -/
theorem isStructurallyUnbalanced_of_exists_isStructurallyUnbalancedNode {G : SignedDigraph V}
    (h : ∃ i, G.IsStructurallyUnbalancedNode i) : G.IsStructurallyUnbalanced :=
  fun hbal ↦ let ⟨i, hi⟩ := h; hi (hbal.isStructurallyBalancedNode i)

/-- If `u ∈ G.closedAncestorNodes i` and `i` is a structurally balanced node, then `u` is also a
structurally balanced node. -/
theorem IsStructurallyBalancedNode.of_mem_closedAncestorNodes {G : SignedDigraph V} {i u : V}
    (hi : G.IsStructurallyBalancedNode i) (hu : u ∈ G.closedAncestorNodes i) :
    G.IsStructurallyBalancedNode u := by
  rw [IsStructurallyBalancedNode, ancestorSubgraph,
    isStructurallyBalanced_iff_exists_signVector] at hi ⊢
  obtain ⟨σ, hσ, hbal⟩ := hi; have hsub := G.closedAncestorNodes_subset_of_mem hu
  exact ⟨fun x ↦ σ ⟨x.1, hsub x.2⟩, fun x ↦ hσ ⟨x.1, hsub x.2⟩,
    fun x y ↦ hbal ⟨x.1, hsub x.2⟩ ⟨y.1, hsub y.2⟩⟩

/-! ### Leaders and followers -/

/-- Set `𝒩_{𝒢_s}` of external in-neighbors of a vertex subset `S`: nodes outside `S` with a
directed edge into `S`. -/
def externalInNeighbors (G : SignedDigraph V) (S : Set V) : Set V :=
  {j | j ∉ S ∧ ∃ i ∈ S, G.HasEdge j i}

/-- Membership in `G.externalInNeighbors S`. -/
@[simp, grind =] theorem mem_externalInNeighbors_iff (G : SignedDigraph V) (S : Set V) (j : V) :
    j ∈ G.externalInNeighbors S ↔ j ∉ S ∧ ∃ i ∈ S, G.HasEdge j i := Iff.rfl

/-- Predicate that `S` receives no directed edges from `V \ S` (`𝒩_{𝒢_s} = ∅`). -/
def HasNoExternalInEdges (G : SignedDigraph V) (S : Set V) : Prop :=
  ∀ j ∉ S, ∀ i ∈ S, ¬ G.HasEdge j i

/-- `G.externalInNeighbors S = ∅` holds if and only if `G.HasNoExternalInEdges S`. -/
@[simp] theorem externalInNeighbors_eq_empty_iff (G : SignedDigraph V) (S : Set V) :
    G.externalInNeighbors S = ∅ ↔ G.HasNoExternalInEdges S := by
  simp only [Set.eq_empty_iff_forall_notMem, mem_externalInNeighbors_iff, HasNoExternalInEdges]
  exact ⟨fun h j hj i hi hji ↦ h j ⟨hj, i, hi, hji⟩, fun h j ⟨hj, i, hi, hji⟩ ↦ h j hj i hi hji⟩

/-- Every closed ancestor set `G.closedAncestorNodes i` has no external in-edges. -/
theorem hasNoExternalInEdges_closedAncestorNodes (G : SignedDigraph V) (i : V) :
    G.HasNoExternalInEdges (G.closedAncestorNodes i) :=
  fun _ hj _ hu hju ↦ hj (closedAncestorNodes_mem_of_hasEdge hu hju)

/-- Node `i` is a leader of `G` if `i` belongs to a vertex subset `S` whose induced subgraph is
strongly connected and has no external in-edges. -/
def IsLeader (G : SignedDigraph V) (i : V) : Prop :=
  ∃ S : Set V, i ∈ S ∧ (G.induce S).IsStronglyConnected ∧ G.HasNoExternalInEdges S

/-- Equivalence of `IsLeader` with existence of an arbitrary strongly connected subgraph `Gs` on
`S ⊆ V` satisfying `G.IsSubgraph S Gs` and `G.externalInNeighbors S = ∅`. -/
theorem isLeader_iff_exists_isSubgraph (G : SignedDigraph V) (i : V) :
    G.IsLeader i ↔ ∃ (S : Set V) (Gs : SignedDigraph S),
      i ∈ S ∧ G.IsSubgraph S Gs ∧ Gs.IsStronglyConnected ∧ G.externalInNeighbors S = ∅ := by
  constructor
  · rintro ⟨S, hi, hSC, hNoExt⟩
    exact ⟨S, G.induce S, hi, G.isSubgraph_induce S, hSC,
      (G.externalInNeighbors_eq_empty_iff S).mpr hNoExt⟩
  · rintro ⟨S, Gs, hi, hsub, hSC, hemp⟩
    have hNoExt := (G.externalInNeighbors_eq_empty_iff S).mp hemp
    refine ⟨S, hi, fun u w hwu ↦ ?_, hNoExt⟩
    have hpG : G.HasDirectedPath u.1 w.1 := hsub.hasDirectedPath (hSC u w hwu)
    have hrel := reflTransGen_induce_of_backward_closed
      (fun _ _ hy hxy ↦ by by_contra hx; exact hNoExt _ hx _ hy hxy) hpG.reflTransGen
    exact (((G.induce S).eq_or_hasDirectedPath_iff_reflTransGen u w).mpr hrel).resolve_left hwu.symm

/-- Node `i` is a follower of `G` if `i` is not a leader. -/
def IsFollower (G : SignedDigraph V) (i : V) : Prop := ¬ G.IsLeader i

/-- Negation characterization of `IsFollower`. -/
@[simp, grind =] theorem isFollower_iff (G : SignedDigraph V) (i : V) :
    G.IsFollower i ↔ ¬ G.IsLeader i := Iff.rfl

/-- Set `ℒ` of leaders of `G`. -/
def leaderSet (G : SignedDigraph V) : Set V := {i | G.IsLeader i}

/-- Membership in `G.leaderSet`. -/
@[simp, grind =] theorem mem_leaderSet_iff (G : SignedDigraph V) (i : V) :
    i ∈ G.leaderSet ↔ G.IsLeader i := Iff.rfl

/-- Set `ℱ` of followers of `G`. -/
def followerSet (G : SignedDigraph V) : Set V := {i | G.IsFollower i}

/-- Membership in `G.followerSet`. -/
@[simp, grind =] theorem mem_followerSet_iff (G : SignedDigraph V) (i : V) :
    i ∈ G.followerSet ↔ G.IsFollower i := Iff.rfl

private theorem isStronglyConnected_closedAncestorNodes_of_parent_path {G : SignedDigraph V}
    {l : V} (h : ∀ j, G.HasDirectedPath j l → G.HasDirectedPath l j) :
    (G.induce (G.closedAncestorNodes l)).IsStronglyConnected := by
  intro u w hwu
  have hui := (G.mem_closedAncestorNodes_iff_reflTransGen l u.1).mp u.2
  have hlw : Relation.ReflTransGen G.HasEdge l w.1 := by
    rcases w.2 with hwl | hw_eq
    · exact (h w.1 hwl).reflTransGen
    · rw [Set.mem_singleton_iff.mp hw_eq]
  have hrel := reflTransGen_induce_of_backward_closed
    (fun _ _ hy hxy ↦ closedAncestorNodes_mem_of_hasEdge hy hxy) (hui.trans hlw)
  exact (((G.induce (G.closedAncestorNodes l)).eq_or_hasDirectedPath_iff_reflTransGen u w).mpr
    hrel).resolve_left hwu.symm

/-- Path characterization of leaders: `i` is a leader if and only if `i` has a directed path back
to every parent node `j` of `i`. -/
theorem isLeader_iff_forall_parent_path (G : SignedDigraph V) (i : V) :
    G.IsLeader i ↔ ∀ j, G.HasDirectedPath j i → G.HasDirectedPath i j :=
  ⟨fun ⟨S, hi, hSC, hNoExt⟩ j hji ↦
    let hj : j ∈ S := (lift_reflTransGen_of_backward_closed
      (fun _ _ hy hxy ↦ by by_contra hx; exact hNoExt _ hx _ hy hxy) hji.reflTransGen hi).1
    (G.isSubgraph_induce S).hasDirectedPath (hSC ⟨i, hi⟩ ⟨j, hj⟩ (Subtype.coe_ne_coe.mp hji.ne)),
   fun h ↦ ⟨G.closedAncestorNodes i, G.self_mem_closedAncestorNodes i,
    isStronglyConnected_closedAncestorNodes_of_parent_path h,
    G.hasNoExternalInEdges_closedAncestorNodes i⟩⟩

/-- The closed ancestor subgraph `G.ancestorSubgraph l` of any leader `l` is strongly connected. -/
theorem IsLeader.isStronglyConnected_ancestorSubgraph {G : SignedDigraph V} {l : V}
    (hl : G.IsLeader l) : (G.ancestorSubgraph l).IsStronglyConnected :=
  isStronglyConnected_closedAncestorNodes_of_parent_path
    ((G.isLeader_iff_forall_parent_path l).mp hl)

/-- On a finite vertex type, every node `w` is reachable from some leader `l ∈ G.leaderSet`. -/
theorem exists_leader_reflTransGen [Finite V] (G : SignedDigraph V) (w : V) :
    ∃ l ∈ G.leaderSet, Relation.ReflTransGen G.HasEdge l w := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let f : V → ℕ := fun u ↦ (G.closedAncestorNodes u).toFinset.card
  obtain ⟨l, hlw, hmin⟩ := (InvImage.wf f Nat.lt_wfRel.wf).has_min (G.closedAncestorNodes w)
    ⟨w, G.self_mem_closedAncestorNodes w⟩
  refine ⟨l, ?_, (G.mem_closedAncestorNodes_iff_reflTransGen w l).mp hlw⟩
  rw [mem_leaderSet_iff, isLeader_iff_forall_parent_path]
  intro j hjl
  have hj_mem_l : j ∈ G.closedAncestorNodes l := Or.inl hjl
  have hsub : (G.closedAncestorNodes j).toFinset ⊆ (G.closedAncestorNodes l).toFinset :=
    fun z hz ↦ Set.mem_toFinset.mpr
      (G.closedAncestorNodes_subset_of_mem hj_mem_l (Set.mem_toFinset.mp hz))
  have heq := Finset.eq_of_subset_of_card_le hsub
    (Nat.not_lt.mp (hmin j (G.closedAncestorNodes_subset_of_mem hlw hj_mem_l)))
  have hl_mem_j : l ∈ G.closedAncestorNodes j := by
    rw [← Set.mem_toFinset, heq, Set.mem_toFinset]; exact G.self_mem_closedAncestorNodes l
  exact ((G.eq_or_hasDirectedPath_iff_reflTransGen l j).mpr
    ((G.mem_closedAncestorNodes_iff_reflTransGen j l).mp hl_mem_j)).resolve_left hjl.ne.symm

/-- Every nonempty finite signed digraph has at least one leader. -/
theorem leaderSet_nonempty [Finite V] [Nonempty V] (G : SignedDigraph V) : G.leaderSet.Nonempty :=
  let ⟨l, hl, _⟩ := G.exists_leader_reflTransGen (Classical.arbitrary V); ⟨l, hl⟩

/-- On a finite signed digraph, every follower is reachable via a directed path from some leader. -/
theorem exists_leader_hasDirectedPath_of_isFollower [Finite V] {G : SignedDigraph V} {w : V}
    (hw : G.IsFollower w) : ∃ l ∈ G.leaderSet, G.HasDirectedPath l w := by
  obtain ⟨l, hl, hrel⟩ := G.exists_leader_reflTransGen w
  exact ⟨l, hl, ((G.eq_or_hasDirectedPath_iff_reflTransGen l w).mpr hrel).resolve_left
    fun heq ↦ hw (heq ▸ hl)⟩

/-- Every rooted node of `G` is a leader. -/
theorem IsRootedNode.isLeader {G : SignedDigraph V} {i : V} (hi : G.IsRootedNode i) :
    G.IsLeader i := (G.isLeader_iff_forall_parent_path i).mpr fun j hji ↦ hi j hji.ne

/-- In a quasi-strongly connected signed digraph, the leader set coincides with the rooted set. -/
theorem IsQuasiStronglyConnected.leaderSet_eq_rootedSet {G : SignedDigraph V}
    (hQSC : G.IsQuasiStronglyConnected) : G.leaderSet = G.rootedSet := by
  ext u; simp only [mem_leaderSet_iff, mem_rootedSet_iff]
  refine ⟨fun hu ↦ ?_, IsRootedNode.isLeader⟩
  obtain ⟨r, hr⟩ := hQSC; by_cases hur : u = r
  · exact hur ▸ hr
  · exact hr.of_reflTransGen
      (((G.isLeader_iff_forall_parent_path u).mp hu r (hr u hur)).reflTransGen)

end SignedDigraph

/-! ### Four-node counterexample for disconnected ancestor balance -/

/-- Four-node signed digraph with edges `0 → 2 (+1)`, `1 → 2 (+1)`, `0 → 3 (+1)`, `1 → 3 (-1)`,
whose closed ancestor subgraphs are all structurally balanced while the full digraph is
structurally unbalanced. -/
def lemma2Counterexample : SignedDigraph (Fin 4) where
  adjWeight := Matrix.of fun i j ↦
    if i = 2 ∧ j = 0 then 1 else if i = 2 ∧ j = 1 then 1
    else if i = 3 ∧ j = 0 then 1 else if i = 3 ∧ j = 1 then -1 else 0
  loopless i := by fin_cases i <;> simp

private theorem lemma2Counterexample_not_hasEdge_from_sink (s : Fin 4) (hs : s = 2 ∨ s = 3)
    (k : Fin 4) : ¬ lemma2Counterexample.HasEdge s k := by
  rcases hs with rfl | rfl <;> fin_cases k <;> simp [SignedDigraph.HasEdge, lemma2Counterexample]

/-- Every node of `lemma2Counterexample` is structurally balanced, yet `lemma2Counterexample`
itself is structurally unbalanced. -/
theorem lemma2Counterexample_all_nodes_balanced_yet_unbalanced :
    (∀ i : Fin 4, lemma2Counterexample.IsStructurallyBalancedNode i) ∧
      lemma2Counterexample.IsStructurallyUnbalanced := by
  constructor
  · intro i
    rw [SignedDigraph.IsStructurallyBalancedNode, SignedDigraph.ancestorSubgraph,
      SignedDigraph.isStructurallyBalanced_iff_exists_signVector]
    by_cases hi3 : i = 3
    · subst hi3
      refine ⟨fun u ↦ if u.1 = 1 then -1 else 1, fun u ↦ by by_cases h1 : u.1 = 1 <;> simp [h1],
        fun ⟨u, hu⟩ ⟨v, _⟩ ↦ ?_⟩
      have hu2 : u ≠ 2 := fun h2 ↦ by
        rcases Relation.ReflTransGen.cases_head
          ((lemma2Counterexample.mem_closedAncestorNodes_iff_reflTransGen 3 2).mp (h2 ▸ hu))
          with h23 | ⟨w, hw, _⟩
        · exact absurd h23 (by decide)
        · exact lemma2Counterexample_not_hasEdge_from_sink 2 (Or.inl rfl) w hw
      fin_cases u <;> fin_cases v <;> simp_all [lemma2Counterexample]
    · refine ⟨fun _ ↦ 1, isSignVector_one, fun ⟨u, hu⟩ ⟨v, _⟩ ↦ ?_⟩
      have hu3 : u ≠ 3 := fun h3 ↦ by
        rcases Relation.ReflTransGen.cases_head
          ((lemma2Counterexample.mem_closedAncestorNodes_iff_reflTransGen i 3).mp (h3 ▸ hu))
          with h3i | ⟨w, hw, _⟩
        · exact hi3 h3i.symm
        · exact lemma2Counterexample_not_hasEdge_from_sink 3 (Or.inr rfl) w hw
      fin_cases u <;> fin_cases v <;> simp_all [lemma2Counterexample]
  · rw [SignedDigraph.IsStructurallyUnbalanced,
      SignedDigraph.isStructurallyBalanced_iff_exists_signVector]
    rintro ⟨σ, hσ, hbal⟩
    have h20 : σ 2 * 1 * σ 0 = 1 := by simpa [lemma2Counterexample] using hbal 2 0
    have h21 : σ 2 * 1 * σ 1 = 1 := by simpa [lemma2Counterexample] using hbal 2 1
    have h30 : σ 3 * 1 * σ 0 = 1 := by simpa [lemma2Counterexample] using hbal 3 0
    have h31 : σ 3 * (-1) * σ 1 = 1 := by simpa [lemma2Counterexample] using hbal 3 1
    have hprod : (σ 2 * 1 * σ 0) * (σ 2 * 1 * σ 1) * (σ 3 * 1 * σ 0) * (σ 3 * (-1) * σ 1) =
        -(σ 0 * σ 0) * (σ 1 * σ 1) * (σ 2 * σ 2) * (σ 3 * σ 3) := by ring
    rw [h20, h21, h30, h31, hσ.mul_self 0, hσ.mul_self 1, hσ.mul_self 2, hσ.mul_self 3] at hprod
    norm_num at hprod

/-! ### Block adjacency and Laplacian decomposition for rooted/non-rooted splits -/

/-- Canonical index equivalence `Fin m ⊕ Fin (n - m) ≃ Fin n` mapping `Sum.inl i` to `i` and
`Sum.inr j` to `j + m`. -/
def finSplitEquiv {n : ℕ} (m : ℕ) (hm : m ≤ n) : Fin m ⊕ Fin (n - m) ≃ Fin n where
  toFun
    | Sum.inl i => ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩
    | Sum.inr j => ⟨j.1 + m, by omega⟩
  invFun k := if h : k.1 < m then Sum.inl ⟨k.1, h⟩ else Sum.inr ⟨k.1 - m, by omega⟩
  left_inv x := by
    rcases x with i | j
    · simp [i.2]
    · have hnot : ¬ j.1 + m < m := by omega
      simp [hnot]
  right_inv k := by
    by_cases h : k.1 < m
    · simp [h]
    · simp only [h, ↓reduceDIte]; ext; simp; omega

/-- Action of `finSplitEquiv` on left summands `Fin m`. -/
@[simp, grind =] theorem finSplitEquiv_inl {n : ℕ} (m : ℕ) (hm : m ≤ n) (i : Fin m) :
    finSplitEquiv m hm (Sum.inl i) = ⟨i.1, Nat.lt_of_lt_of_le i.2 hm⟩ := rfl

/-- Action of `finSplitEquiv` on right summands `Fin (n - m)`. -/
@[simp, grind =] theorem finSplitEquiv_inr {n : ℕ} (m : ℕ) (hm : m ≤ n) (j : Fin (n - m)) :
    finSplitEquiv m hm (Sum.inr j) = ⟨j.1 + m, by omega⟩ := rfl

namespace SignedDigraph

/-- Predicate that the rooted nodes of `G : SignedDigraph (Fin n)` are precisely the first `m`
indices `{0, …, m - 1}`. -/
def IsStandardRootedSplit {n : ℕ} (G : SignedDigraph (Fin n)) (m : ℕ) (_hm : m ≤ n) : Prop :=
  ∀ i : Fin n, G.IsRootedNode i ↔ i.1 < m

/-- Characterization of `IsStandardRootedSplit`: `G.IsRootedNode i ↔ i.1 < m` for all `i`. -/
@[simp, grind =] theorem isStandardRootedSplit_iff {n : ℕ} (G : SignedDigraph (Fin n)) (m : ℕ)
    (hm : m ≤ n) : G.IsStandardRootedSplit m hm ↔ ∀ i : Fin n, G.IsRootedNode i ↔ i.1 < m := Iff.rfl

/-- Under `IsStandardRootedSplit m hm` and `IsQuasiStronglyConnected`, `1 ≤ m`. -/
theorem one_le_of_isQuasiStronglyConnected_of_isStandardRootedSplit {n : ℕ}
    {G : SignedDigraph (Fin n)} {m : ℕ} {hm : m ≤ n}
    (hQSC : G.IsQuasiStronglyConnected) (hsplit : G.IsStandardRootedSplit m hm) : 1 ≤ m := by
  obtain ⟨r, hr⟩ := hQSC; have hlt := (hsplit r).mp hr; omega

/-- Rooted induced subgraph `𝒢_r` on `Fin m`. -/
def rootedSubgraph {n : ℕ} (G : SignedDigraph (Fin n)) (m : ℕ) (hm : m ≤ n) :
    SignedDigraph (Fin m) where
  adjWeight := Matrix.of fun i j ↦
    G.adjWeight (finSplitEquiv m hm (Sum.inl i)) (finSplitEquiv m hm (Sum.inl j))
  loopless i := by simp

/-- Entrywise adjacency weight of `G.rootedSubgraph m hm`. -/
@[simp, grind =] theorem rootedSubgraph_adjWeight {n : ℕ} (G : SignedDigraph (Fin n))
    (m : ℕ) (hm : m ≤ n) (i j : Fin m) : (G.rootedSubgraph m hm).adjWeight i j =
      G.adjWeight (finSplitEquiv m hm (Sum.inl i)) (finSplitEquiv m hm (Sum.inl j)) := rfl

/-- Non-rooted induced subgraph `𝒢_{nr}` on `Fin (n - m)`. -/
def nonRootedSubgraph {n : ℕ} (G : SignedDigraph (Fin n)) (m : ℕ) (hm : m ≤ n) :
    SignedDigraph (Fin (n - m)) where
  adjWeight := Matrix.of fun i j ↦
    G.adjWeight (finSplitEquiv m hm (Sum.inr i)) (finSplitEquiv m hm (Sum.inr j))
  loopless i := by simp

/-- Entrywise adjacency weight of `G.nonRootedSubgraph m hm`. -/
@[simp, grind =] theorem nonRootedSubgraph_adjWeight {n : ℕ} (G : SignedDigraph (Fin n))
    (m : ℕ) (hm : m ≤ n) (i j : Fin (n - m)) : (G.nonRootedSubgraph m hm).adjWeight i j =
      G.adjWeight (finSplitEquiv m hm (Sum.inr i)) (finSplitEquiv m hm (Sum.inr j)) := rfl

/-- Cross-block adjacency matrix `A_{rnr}` of size `(n - m) × m` from rooted to non-rooted nodes. -/
def adjRnr {n : ℕ} (G : SignedDigraph (Fin n)) (m : ℕ) (hm : m ≤ n) :
    Matrix (Fin (n - m)) (Fin m) ℝ :=
  Matrix.of fun i j ↦ G.adjWeight (finSplitEquiv m hm (Sum.inr i)) (finSplitEquiv m hm (Sum.inl j))

/-- Entrywise formula for `G.adjRnr m hm`. -/
@[simp, grind =] theorem adjRnr_apply {n : ℕ} (G : SignedDigraph (Fin n)) (m : ℕ) (hm : m ≤ n)
    (i : Fin (n - m)) (j : Fin m) : G.adjRnr m hm i j =
      G.adjWeight (finSplitEquiv m hm (Sum.inr i)) (finSplitEquiv m hm (Sum.inl j)) := rfl

/-- Vector `b_i = ∑ j : Fin m, |a_{(i+m), j}|` of absolute in-weights from the rooted block. -/
def inDegreeFromRootsVec {n : ℕ} (G : SignedDigraph (Fin n)) (m : ℕ) (hm : m ≤ n) :
    Fin (n - m) → ℝ := fun i ↦ ∑ j : Fin m, |G.adjRnr m hm i j|

/-- Coordinate formula for `G.inDegreeFromRootsVec m hm`. -/
@[simp, grind =] theorem inDegreeFromRootsVec_apply {n : ℕ} (G : SignedDigraph (Fin n))
    (m : ℕ) (hm : m ≤ n) (i : Fin (n - m)) :
    G.inDegreeFromRootsVec m hm i = ∑ j : Fin m, |G.adjRnr m hm i j| := rfl

/-- Entries of `G.inDegreeFromRootsVec m hm` are nonnegative. -/
theorem inDegreeFromRootsVec_nonneg {n : ℕ} (G : SignedDigraph (Fin n)) (m : ℕ) (hm : m ≤ n)
    (i : Fin (n - m)) : 0 ≤ G.inDegreeFromRootsVec m hm i :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Diagonal matrix `B = diag(b_1, …, b_{n-m})` of absolute in-degrees from rooted nodes. -/
def inDegreeFromRootsDiag {n : ℕ} (G : SignedDigraph (Fin n)) (m : ℕ) (hm : m ≤ n) :
    Matrix (Fin (n - m)) (Fin (n - m)) ℝ := Matrix.diagonal (G.inDegreeFromRootsVec m hm)

/-- Under `IsStandardRootedSplit m hm`, any entry from `inr j` into `inl i` vanishes. -/
theorem adjWeight_inl_inr_eq_zero {n : ℕ} {G : SignedDigraph (Fin n)} {m : ℕ} {hm : m ≤ n}
    (hsplit : G.IsStandardRootedSplit m hm) (i : Fin m) (j : Fin (n - m)) :
    G.adjWeight (finSplitEquiv m hm (Sum.inl i)) (finSplitEquiv m hm (Sum.inr j)) = 0 := by
  refine adjWeight_eq_zero_of_mem_rootedSet_of_mem_nonRootedSet ((hsplit _).mpr i.2) fun hroot ↦ ?_
  have hlt := (hsplit _).mp hroot; simp only [finSplitEquiv_inr] at hlt; omega

/-- Block lower-triangular decomposition of the adjacency matrix `A` along `finSplitEquiv m hm`. -/
theorem adjWeight_submatrix_finSplitEquiv {n : ℕ} {G : SignedDigraph (Fin n)} {m : ℕ} {hm : m ≤ n}
    (hsplit : G.IsStandardRootedSplit m hm) :
    G.adjWeight.submatrix (finSplitEquiv m hm) (finSplitEquiv m hm) =
      Matrix.fromBlocks (G.rootedSubgraph m hm).adjWeight 0
        (G.adjRnr m hm) (G.nonRootedSubgraph m hm).adjWeight := by
  ext (i | i) (j | j)
  · rfl
  · exact adjWeight_inl_inr_eq_zero hsplit i j
  · rfl
  · rfl

/-- Block lower-triangular decomposition of the signed Laplacian matrix `L` along
`finSplitEquiv m hm` into `L_r`, `0`, `-A_{rnr}`, and `L_{nr} + B`. -/
theorem laplacian_submatrix_finSplitEquiv {n : ℕ} {G : SignedDigraph (Fin n)} {m : ℕ} {hm : m ≤ n}
    (hsplit : G.IsStandardRootedSplit m hm) :
    G.laplacian.submatrix (finSplitEquiv m hm) (finSplitEquiv m hm) =
      Matrix.fromBlocks (G.rootedSubgraph m hm).laplacian 0
        (-G.adjRnr m hm) ((G.nonRootedSubgraph m hm).laplacian + G.inDegreeFromRootsDiag m hm) := by
  ext x y; rcases x with i | i <;> rcases y with j | j
  · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁]
    by_cases hij : i = j
    · subst hij
      rw [laplacian_diag, laplacian_diag, ← Equiv.sum_comp (finSplitEquiv m hm),
        Fintype.sum_sum_type]
      have hzero : ∑ k : Fin (n - m),
          |G.adjWeight (finSplitEquiv m hm (Sum.inl i)) (finSplitEquiv m hm (Sum.inr k))| = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [adjWeight_inl_inr_eq_zero hsplit i k, abs_zero]
      rw [hzero, add_zero]; rfl
    · rw [G.laplacian_offDiag ((finSplitEquiv m hm).injective.ne (Sum.inl_injective.ne hij)),
        (G.rootedSubgraph m hm).laplacian_offDiag hij, rootedSubgraph_adjWeight]
  · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    rw [G.laplacian_offDiag ((finSplitEquiv m hm).injective.ne Sum.inl_ne_inr),
      adjWeight_inl_inr_eq_zero hsplit i j, neg_zero]
  · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply]
    rw [G.laplacian_offDiag ((finSplitEquiv m hm).injective.ne Sum.inr_ne_inl), adjRnr_apply]
  · simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, Matrix.add_apply]
    by_cases hij : i = j
    · subst hij
      rw [laplacian_diag, laplacian_diag, inDegreeFromRootsDiag, Matrix.diagonal_apply_eq,
        ← Equiv.sum_comp (finSplitEquiv m hm), Fintype.sum_sum_type, add_comm]
      rfl
    · rw [G.laplacian_offDiag ((finSplitEquiv m hm).injective.ne (Sum.inr_injective.ne hij)),
        (G.nonRootedSubgraph m hm).laplacian_offDiag hij, inDegreeFromRootsDiag,
        Matrix.diagonal_apply_ne _ hij, add_zero, nonRootedSubgraph_adjWeight]

/-- Determinant factorization `det L = det L_r * det (L_{nr} + B)` under a standard rooted split. -/
theorem det_laplacian_eq_mul_of_isStandardRootedSplit {n : ℕ} {G : SignedDigraph (Fin n)}
    {m : ℕ} {hm : m ≤ n} (hsplit : G.IsStandardRootedSplit m hm) :
    G.laplacian.det = (G.rootedSubgraph m hm).laplacian.det *
      ((G.nonRootedSubgraph m hm).laplacian + G.inDegreeFromRootsDiag m hm).det := by
  rw [← Matrix.det_submatrix_equiv_self (finSplitEquiv m hm) G.laplacian,
    laplacian_submatrix_finSplitEquiv hsplit, Matrix.det_fromBlocks_zero₁₂]

/-- Under `IsStandardRootedSplit m hm`, `G.rootedSubgraph m hm` is strongly connected. -/
theorem isStronglyConnected_rootedSubgraph {n : ℕ} {G : SignedDigraph (Fin n)}
    {m : ℕ} {hm : m ≤ n} (hsplit : G.IsStandardRootedSplit m hm) :
    (G.rootedSubgraph m hm).IsStronglyConnected := by
  let e : Fin m ≃ G.rootedSet :=
    { toFun := fun i ↦ ⟨finSplitEquiv m hm (Sum.inl i), (hsplit _).mpr i.2⟩
      invFun := fun r ↦ ⟨r.1.1, (hsplit r.1).mp r.2⟩
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  have heq : G.rootedSubgraph m hm = (G.induce G.rootedSet).reindex e := by ext i j; rfl
  rw [heq, isStronglyConnected_reindex_iff]; exact G.isStronglyConnected_induce_rootedSet

/-- Under `IsStandardRootedSplit m hm`, `G` satisfies `C1 ∨ C2` if and only if every directed
cycle of `G.rootedSubgraph m hm` is positive. -/
theorem satisfiesC1_or_satisfiesC2_iff_rootedSubgraph {n : ℕ} {G : SignedDigraph (Fin n)}
    {m : ℕ} {hm : m ≤ n} (hsplit : G.IsStandardRootedSplit m hm) :
    (G.SatisfiesC1 ∨ G.SatisfiesC2) ↔
      ∀ c, (G.rootedSubgraph m hm).IsDirectedCycle c →
        (G.rootedSubgraph m hm).IsPositiveCycle c := by
  rw [satisfiesC1_or_satisfiesC2_iff]
  let f : Fin m → Fin n := fun i ↦ finSplitEquiv m hm (Sum.inl i)
  have hf_inj : Function.Injective f := (finSplitEquiv m hm).injective.comp Sum.inl_injective
  have map_prod : ∀ (first curr : Fin m) (rest : List (Fin m)),
      (List.zipWith (fun u v ↦ G.adjWeight v u)
        (f curr :: rest.map f) (rest.map f ++ [f first])).prod =
      (List.zipWith (fun u v ↦ (G.rootedSubgraph m hm).adjWeight v u)
        (curr :: rest) (rest ++ [first])).prod := by
    intro first curr rest; induction rest generalizing curr with
    | nil => rfl
    | cons next tl ih =>
      simp only [List.map_cons, List.cons_append, List.zipWith_cons_cons, List.prod_cons]
      rw [ih next]; rfl
  constructor
  · intro h c hc; refine ⟨hc, ?_⟩; rcases hc with ⟨hlen, hnodup, hchain, hclose⟩
    match c with
    | [] => simp at hlen
    | a :: rest =>
      let cf : List (Fin n) := (a :: rest).map f
      have hcfne : cf ≠ [] := by simp [cf]
      have hne : a :: rest ≠ [] := List.cons_ne_nil a rest
      have hcfroot : G.IsRootedCycle cf :=
        ⟨⟨by simpa [cf] using hlen, hnodup.map hf_inj,
          List.isChain_map_of_isChain f (fun _ _ hab ↦ hab) hchain, fun _ ↦ by
            rw [List.getLast_map hcfne, List.head_map hcfne]; exact hclose hne⟩,
          fun u hu ↦ let ⟨i, _, hi⟩ := List.mem_map.mp hu; hi ▸ (hsplit _).mpr i.2⟩
      simpa [cf, cycleWeightProd_cons, map_prod a a rest] using (h cf hcfroot).2
  · intro h c ⟨hc, hroots⟩; refine ⟨hc, ?_⟩; rcases hc with ⟨hlen, hnodup, hchain, hclose⟩
    match c with
    | [] => simp at hlen
    | a :: rest =>
      let b : Fin m := ⟨a.1, (hsplit a).mp (hroots a (by simp))⟩
      let tl : List (Fin m) := rest.attach.map fun x ↦
        ⟨x.1.1, (hsplit x.1).mp (hroots x.1 (List.mem_cons_of_mem a x.2))⟩
      have htl_map : tl.map f = rest := by
        simp only [tl, List.map_map]
        have hfg : (f ∘ fun x : {u // u ∈ rest} ↦
            (⟨x.1.1, (hsplit x.1).mp (hroots x.1 (List.mem_cons_of_mem a x.2))⟩ : Fin m)) =
            Subtype.val := by ext; rfl
        rw [hfg, List.attach_map_subtype_val]
      have hfb : f b = a := by ext; rfl
      have hmap_cr : (b :: tl).map f = a :: rest := by simp [hfb, htl_map]
      have hcr_close : ∀ hne' : b :: tl ≠ [],
          (G.rootedSubgraph m hm).HasEdge ((b :: tl).getLast hne') ((b :: tl).head hne') := by
        intro hne'
        have hne : a :: rest ≠ [] := List.cons_ne_nil a rest
        have h1 : f ((b :: tl).getLast hne') = (a :: rest).getLast hne := by
          calc f ((b :: tl).getLast hne')
            _ = ((b :: tl).map f).getLast (by simp) := (List.getLast_map (f := f) (by simp)).symm
            _ = (a :: rest).getLast hne := by congr 1
        change G.HasEdge (f ((b :: tl).getLast hne')) (f b)
        rw [h1, hfb]; exact hclose hne
      have hpos := (h (b :: tl) ⟨by simpa [← List.length_map f, hmap_cr] using hlen,
        List.Nodup.of_map f (hmap_cr.symm ▸ hnodup),
        List.isChain_of_isChain_map f (fun _ _ hab ↦ hab) (hmap_cr.symm ▸ hchain), hcr_close⟩).2
      rw [cycleWeightProd_cons] at hpos ⊢
      rw [← hfb, ← htl_map, map_prod b b tl]
      exact hpos

/-- Every finite signed digraph `G : SignedDigraph V` can be reindexed to `Fin (Fintype.card V)`
so that its rooted nodes form the initial prefix `Fin m` (`IsStandardRootedSplit m hm`). -/
theorem exists_reindex_isStandardRootedSplit {V : Type*} [Fintype V] (G : SignedDigraph V) :
    ∃ (m : ℕ) (hm : m ≤ Fintype.card V) (e : Fin (Fintype.card V) ≃ V),
      (G.reindex e).IsStandardRootedSplit m hm := by
  classical
  let m : ℕ := Fintype.card G.rootedSet
  have hm : m ≤ Fintype.card V := Fintype.card_subtype_le G.IsRootedNode
  let er : Fin m ≃ G.rootedSet := (Fintype.equivFin G.rootedSet).symm
  let enr : Fin (Fintype.card V - m) ≃ (G.rootedSetᶜ : Set V) :=
    (finCongr (Fintype.card_compl_set G.rootedSet).symm).trans
      (Fintype.equivFin (G.rootedSetᶜ : Set V)).symm
  let e : Fin (Fintype.card V) ≃ V :=
    (finSplitEquiv m hm).symm.trans ((Equiv.sumCongr er enr).trans (Equiv.Set.sumCompl G.rootedSet))
  refine ⟨m, hm, e, fun i ↦ ?_⟩
  rw [isRootedNode_reindex_iff]; by_cases hi : i.1 < m
  · simp only [hi, iff_true]
    have hsymm : (finSplitEquiv m hm).symm i = Sum.inl ⟨i.1, hi⟩ :=
      (finSplitEquiv m hm).injective (by simp)
    have heval : e i = (er ⟨i.1, hi⟩).1 := by simp [e, hsymm]
    rw [heval]; exact (er ⟨i.1, hi⟩).2
  · simp only [hi, iff_false]
    have hsymm : (finSplitEquiv m hm).symm i = Sum.inr ⟨i.1 - m, by omega⟩ := by
      apply (finSplitEquiv m hm).injective; ext; simp; omega
    have heval : e i = (enr ⟨i.1 - m, by omega⟩).1 := by simp [e, hsymm]
    rw [heval]; exact (enr ⟨i.1 - m, by omega⟩).2

/-- Under `IsQuasiStronglyConnected` and `IsStandardRootedSplit m hm`, every non-rooted index
`j : Fin (n - m)` is reachable in `G.nonRootedSubgraph m hm` from some `u : Fin (n - m)` with
strictly positive `G.inDegreeFromRootsVec m hm u`. -/
theorem exists_pos_inDegreeFromRootsVec_reflTransGen {n : ℕ} {G : SignedDigraph (Fin n)}
    {m : ℕ} {hm : m ≤ n} (hQSC : G.IsQuasiStronglyConnected)
    (hsplit : G.IsStandardRootedSplit m hm) (j : Fin (n - m)) :
    ∃ u : Fin (n - m), 0 < G.inDegreeFromRootsVec m hm u ∧
      Relation.ReflTransGen (G.nonRootedSubgraph m hm).HasEdge u j := by
  have hj_nr : finSplitEquiv m hm (Sum.inr j) ∈ G.nonRootedSet := fun hr ↦ by
    have hlt := (hsplit _).mp hr; simp only [finSplitEquiv_inr] at hlt; omega
  obtain ⟨r, u, hru, huj⟩ :=
    hQSC.exists_edge_from_rooted_and_reflTransGen_nonRooted ⟨_, hj_nr⟩
  have hu_ge : m ≤ u.1.1 := by
    by_contra hlt; exact u.2 ((hsplit u.1).mpr (Nat.lt_of_not_ge hlt))
  let u₀ : Fin (n - m) := ⟨u.1.1 - m, by omega⟩
  have hu_eq : finSplitEquiv m hm (Sum.inr u₀) = u.1 := by ext; simp [u₀]; omega
  let r₀ : Fin m := ⟨r.1.1, (hsplit r.1).mp r.2⟩
  have hr_eq : finSplitEquiv m hm (Sum.inl r₀) = r.1 := by ext; rfl
  refine ⟨u₀, ?_, ?_⟩
  · rw [inDegreeFromRootsVec_apply]
    refine Finset.sum_pos' (fun k _ ↦ abs_nonneg _) ⟨r₀, Finset.mem_univ r₀, ?_⟩
    rw [abs_pos, adjRnr_apply, hu_eq, hr_eq]; exact hru
  · have step : ∀ {x y : G.nonRootedSet},
        Relation.ReflTransGen (G.induce G.nonRootedSet).HasEdge x y →
        ∀ (x' y' : Fin (n - m)),
          finSplitEquiv m hm (Sum.inr x') = x.1 → finSplitEquiv m hm (Sum.inr y') = y.1 →
          Relation.ReflTransGen (G.nonRootedSubgraph m hm).HasEdge x' y' := by
      intro x y hxy; induction hxy with
      | refl =>
        intro x' y' hx' hy'
        exact Sum.inr_injective ((finSplitEquiv m hm).injective (hx'.trans hy'.symm)) ▸
          Relation.ReflTransGen.refl
      | @tail b c _ hbc ih =>
        intro x' y' hx' hy'
        have hb_ge : m ≤ b.1.1 := by
          by_contra hlt; exact b.2 ((hsplit b.1).mpr (Nat.lt_of_not_ge hlt))
        let b' : Fin (n - m) := ⟨b.1.1 - m, by omega⟩
        have hb' : finSplitEquiv m hm (Sum.inr b') = b.1 := by ext; simp [b']; omega
        refine (ih x' b' hx' hb').tail ?_
        change G.adjWeight (finSplitEquiv m hm (Sum.inr y'))
          (finSplitEquiv m hm (Sum.inr b')) ≠ 0
        rw [hy', hb']; exact hbc
    exact step huj u₀ j hu_eq rfl

end SignedDigraph

end Papers.arxiv_2105_02402
