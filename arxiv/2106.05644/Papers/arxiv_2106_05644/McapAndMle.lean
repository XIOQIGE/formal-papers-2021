module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Wang, Huikang Liu, Zirui Zhou, Anthony
   Man-Cho So, "Optimal Non-Convex Exact Recovery in Stochastic Block Model via Projected Power
   Method", arXiv:2106.05644, https://arxiv.org/abs/2106.05644. Original paper copyright (c)
   2021 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_05644.Defs
public import Papers.arxiv_2106_05644.ContractionAndTail
public import Papers.arxiv_2106_05644.Projection
public import PaperLib.Optimization.IntegerProgramming.BipartiteIncidence
public import PaperLib.Optimization.Combinatorial.MinCostAssignment
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximum-Likelihood Formulation, Total Unimodularity, MCAP Equivalence, and `lem:contra` Erratum

This module formalizes the optimization formulations and structural definitions from Sections 2–3
and Appendices A–B of `arXiv:2106.05644v1` (Wang–Liu–Zhou–So) under standard Lean axioms, and
provides disproofs demonstrating why the omitted hypothesis `q ≤ p` (or `|p - q|`) in Lemma
`lem:contra` is necessary:

- **Maximum-likelihood formulation**: `mleObjective` (`⟪A * H, H⟫_ℝ`),
  permutation invariance `mleObjective_mul_perm`, and `IsMleSolution` with permutation
  equivariance `isMleSolution_mul_perm_iff`.
- **Total unimodularity and constraint matrix**: `IsTotallyUnimodularPaper`
  matching `\label{def:TU}` verbatim (`(A.submatrix f g).det ∈ {1, -1}` whenever nonsingular),
  equivalence `isTotallyUnimodularPaper_iff_isTotallyUnimodular` with
  `Matrix.IsTotallyUnimodular`, and `bipartiteConstraintMatrix_isTotallyUnimodular` for the
  complete bipartite incidence constraint matrix `Matrix.bipartiteIncidence (Fin n) (Fin K) ℝ`
  of `clusteringPolytope n K`.
- **Minimum-cost assignment problem**: graph-theoretic
  subgraph formulation on `completeBipartiteGraph (Fin n) (Fin K)` via
  `IsMcapFeasibleSubgraph`, `mcapSubgraphCost`, and `IsMcapOptimalSubgraph`, explicit
  bijection `mcapSubgraphOfAssign`, equivalence with `IsFeasibleAssignment` and
  `IsOptimalAssignment`, and `ppmProjection_iff_exists_isMcapOptimalSubgraph` bridging
  `\label{project-H}` to `\label{def:MCAP}` and `\label{prop:MCAP}` (complementing
  `solvePpmProjection_spec` in `Projection.lean`).
- **Disproof of literal `\label{lem:contra}` when `p < q`**: both deterministic
  (`lem_contra_false_of_lt_deterministic`) and probability-`1` symmetric SBM
  (`lem_contra_false_of_lt_sbm`) counterexamples showing that omitting `q ≤ p` (or `|p - q|`)
  in `\label{lem:contra}` violates the contraction inequality.

## Main declarations

- `Papers.arxiv_2106_05644.mleObjective`, `Papers.arxiv_2106_05644.mleObjective_mul_perm`,
  `Papers.arxiv_2106_05644.IsMleSolution`, `Papers.arxiv_2106_05644.isMleSolution_mul_perm_iff`
- `Papers.arxiv_2106_05644.IsTotallyUnimodularPaper`,
  `Papers.arxiv_2106_05644.isTotallyUnimodularPaper_iff_isTotallyUnimodular`,
  `Papers.arxiv_2106_05644.bipartiteConstraintMatrix_isTotallyUnimodular`
- `Papers.arxiv_2106_05644.IsMcapFeasibleSubgraph`,
  `Papers.arxiv_2106_05644.mcapSubgraphCost`,
  `Papers.arxiv_2106_05644.IsMcapOptimalSubgraph`,
  `Papers.arxiv_2106_05644.mcapSubgraphOfAssign`,
  `Papers.arxiv_2106_05644.isMcapFeasibleSubgraph_iff_exists_isFeasibleAssignment`,
  `Papers.arxiv_2106_05644.isMcapOptimalSubgraph_iff_exists_isOptimalAssignment`,
  `Papers.arxiv_2106_05644.ppmProjection_iff_exists_isMcapOptimalSubgraph`
- `Papers.arxiv_2106_05644.lem_contra_false_of_lt_deterministic`,
  `Papers.arxiv_2106_05644.lem_contra_false_of_lt_sbm`

## Source correspondence

- `PPM.tex`, `\label{lem:contra}`.

## Formalization Notes

- In `\label{lem:contra}` (`PPM.tex`, lines 452–457; proof lines 1426–1432), the paper omits
  `q ≤ p` (or `|p - q|`), writing `(4 ε n / √K) (p - q) + spectralNorm Δ` directly. When
  `p < q`, this factor is negative and the bound can fail (`lem_contra_false_of_lt_deterministic`
  and `lem_contra_false_of_lt_sbm`); the sound formulations in `ContractionAndTail.lean` use
  `|p - q|` (`frobenius_norm_mul_sub_le_of_isBalanced_abs`) or require `q ≤ p`
  (`frobenius_norm_mul_sub_le_of_isBalanced`).
-/

public section

namespace Papers.arxiv_2106_05644

open Matrix MeasureTheory Optimization.MinCostAssignment ProbabilityTheory SimpleGraph
open scoped BigOperators InnerProductSpace Matrix.Norms.Frobenius ProbabilityTheory

/-! ### Maximum-Likelihood Formulation -/

section MaximumLikelihood

private theorem isPermutationMatrix_transpose_aux {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ : Q.IsPermutationMatrix) : Qᵀ.IsPermutationMatrix := by
  obtain ⟨σ, rfl⟩ := (Matrix.isPermutationMatrix_def Q).mp hQ
  rw [Matrix.transpose_permMatrix]
  exact (Matrix.isPermutationMatrix_def _).mpr ⟨σ⁻¹, rfl⟩

private theorem permMatrix_mul_transpose_aux {K : ℕ} {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ : Q.IsPermutationMatrix) : Q * Qᵀ = 1 ∧ Qᵀ * Q = 1 := by
  obtain ⟨σ, rfl⟩ := (Matrix.isPermutationMatrix_def Q).mp hQ
  rw [Matrix.transpose_permMatrix, ← Matrix.permMatrix_mul, ← Matrix.permMatrix_mul,
    inv_mul_cancel, mul_inv_cancel, Matrix.permMatrix_one]
  exact ⟨rfl, rfl⟩

private theorem frobenius_inner_mul_perm {n K : ℕ} (X Y : Matrix (Fin n) (Fin K) ℝ)
    {Q : Matrix (Fin K) (Fin K) ℝ} (hQ : Q.IsPermutationMatrix) :
    ⟪X * Q, Y * Q⟫_ℝ = ⟪X, Y⟫_ℝ := by
  have hadd : ‖X * Q + Y * Q‖ = ‖X + Y‖ := by
    rw [← Matrix.add_mul, frobenius_norm_mul_perm _ hQ]
  have hsub : ‖X * Q - Y * Q‖ = ‖X - Y‖ := by
    rw [← Matrix.sub_mul, frobenius_norm_mul_perm _ hQ]
  have h1 := norm_add_sq_real (X * Q) (Y * Q)
  have h2 := norm_sub_sq_real (X * Q) (Y * Q)
  have h3 := norm_add_sq_real X Y
  have h4 := norm_sub_sq_real X Y
  rw [hadd, frobenius_norm_mul_perm X hQ, frobenius_norm_mul_perm Y hQ] at h1
  rw [hsub, frobenius_norm_mul_perm X hQ, frobenius_norm_mul_perm Y hQ] at h2
  linarith

/-- Objective function `\langle A H, H \rangle` of the discrete maximum-likelihood problem. -/
noncomputable def mleObjective {n K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin n) (Fin K) ℝ) : ℝ :=
  ⟪A * H, H⟫_ℝ

/-- Definitional unfolding of `mleObjective`. -/
theorem mleObjective_def {n K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin n) (Fin K) ℝ) :
    mleObjective A H = ⟪A * H, H⟫_ℝ := by
  rfl

/-- Right multiplication by a permutation matrix `Q` leaves `mleObjective A H` invariant. -/
theorem mleObjective_mul_perm {n K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin n) (Fin K) ℝ) {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ : Q.IsPermutationMatrix) :
    mleObjective A (H * Q) = mleObjective A H := by
  rw [mleObjective_def, mleObjective_def, ← Matrix.mul_assoc, frobenius_inner_mul_perm _ _ hQ]

/-- A matrix `H` is a discrete maximum-likelihood solution if
`H ∈ discreteFeasibleSet n K` and `mleObjective A G ≤ mleObjective A H` for all
`G ∈ discreteFeasibleSet n K`. -/
def IsMleSolution {n K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin n) (Fin K) ℝ) : Prop :=
  H ∈ discreteFeasibleSet n K ∧
    ∀ G ∈ discreteFeasibleSet n K, mleObjective A G ≤ mleObjective A H

/-- Definitional unfolding of `IsMleSolution`. -/
theorem isMleSolution_def {n K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H : Matrix (Fin n) (Fin K) ℝ) :
    IsMleSolution A H =
      (H ∈ discreteFeasibleSet n K ∧
        ∀ G ∈ discreteFeasibleSet n K, mleObjective A G ≤ mleObjective A H) := by
  rfl

/-- Characterization of `IsMleSolution`. -/
@[simp, grind =]
theorem isMleSolution_iff {n K : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {H : Matrix (Fin n) (Fin K) ℝ} :
    IsMleSolution A H ↔
      H ∈ discreteFeasibleSet n K ∧
        ∀ G ∈ discreteFeasibleSet n K, mleObjective A G ≤ mleObjective A H := by
  rfl

/-- Column permutations preserve and reflect discrete maximum-likelihood optimality. -/
theorem isMleSolution_mul_perm_iff {n K : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {H : Matrix (Fin n) (Fin K) ℝ} {Q : Matrix (Fin K) (Fin K) ℝ}
    (hQ : Q.IsPermutationMatrix) :
    IsMleSolution A (H * Q) ↔ IsMleSolution A H := by
  simp only [isMleSolution_iff, mleObjective_mul_perm _ _ hQ]
  refine and_congr_left fun _ ↦ ⟨fun hHQ ↦ ?_, fun hH ↦ mul_perm_mem_discreteFeasibleSet hH hQ⟩
  have h := mul_perm_mem_discreteFeasibleSet hHQ (isPermutationMatrix_transpose_aux hQ)
  rwa [Matrix.mul_assoc, (permMatrix_mul_transpose_aux hQ).1, Matrix.mul_one] at h

/-- Whenever `0 < K` and `K ∣ n`, the discrete maximum-likelihood problem admits a solution. -/
theorem exists_isMleSolution {n K : ℕ} (hK : 0 < K) (hdvd : K ∣ n)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ H : Matrix (Fin n) (Fin K) ℝ, IsMleSolution A H := by
  classical
  have hne : (discreteFeasibleSet n K).Nonempty := discreteFeasibleSet_nonempty hK hdvd
  let S : Finset (Matrix (Fin n) (Fin K) ℝ) := (discreteFeasibleSet_finite n K).toFinset
  have hSne : S.Nonempty := by rwa [Set.Finite.toFinset_nonempty]
  obtain ⟨H, hHS, hmax⟩ := S.exists_max_image (mleObjective A) hSne
  refine ⟨H, (discreteFeasibleSet_finite n K).mem_toFinset.mp hHS, fun G hG ↦ ?_⟩
  exact hmax G ((discreteFeasibleSet_finite n K).mem_toFinset.mpr hG)

end MaximumLikelihood

/-! ### Total Unimodularity and Constraint Matrix -/

section TotalUnimodularity

/-- Paper definition of total unimodularity: every nonsingular square
submatrix of `A` has determinant equal to `1` or `-1`. -/
def IsTotallyUnimodularPaper {ι κ : Type*} (A : Matrix ι κ ℝ) : Prop :=
  ∀ k : ℕ, ∀ (f : Fin k → ι) (g : Fin k → κ),
    Function.Injective f → Function.Injective g →
    (A.submatrix f g).det ≠ 0 →
    (A.submatrix f g).det = 1 ∨ (A.submatrix f g).det = -1

/-- Definitional unfolding of `IsTotallyUnimodularPaper`. -/
theorem isTotallyUnimodularPaper_def {ι κ : Type*} (A : Matrix ι κ ℝ) :
    IsTotallyUnimodularPaper A =
      (∀ k : ℕ, ∀ (f : Fin k → ι) (g : Fin k → κ),
        Function.Injective f → Function.Injective g →
        (A.submatrix f g).det ≠ 0 →
        (A.submatrix f g).det = 1 ∨ (A.submatrix f g).det = -1) := by
  rfl

/-- Characterization of `IsTotallyUnimodularPaper`. -/
@[simp, grind =]
theorem isTotallyUnimodularPaper_iff {ι κ : Type*} {A : Matrix ι κ ℝ} :
    IsTotallyUnimodularPaper A ↔
      ∀ k : ℕ, ∀ (f : Fin k → ι) (g : Fin k → κ),
        Function.Injective f → Function.Injective g →
        (A.submatrix f g).det ≠ 0 →
        (A.submatrix f g).det = 1 ∨ (A.submatrix f g).det = -1 := by
  rfl

/-- Equivalence between `IsTotallyUnimodularPaper` and Mathlib's `Matrix.IsTotallyUnimodular`. -/
theorem isTotallyUnimodularPaper_iff_isTotallyUnimodular {ι κ : Type*}
    {A : Matrix ι κ ℝ} :
    IsTotallyUnimodularPaper A ↔ A.IsTotallyUnimodular := by
  constructor
  · intro hA k f g hf hg
    by_cases h0 : (A.submatrix f g).det = 0
    · exact ⟨0, by simp [h0]⟩
    · rcases hA k f g hf hg h0 with h1 | hn1
      · exact ⟨1, by simp [h1]⟩
      · exact ⟨-1, by simp [hn1]⟩
  · intro hA k f g hf hg hne
    obtain ⟨s, hs⟩ := hA k f g hf hg
    cases s with
    | zero => exact False.elim (hne (by simpa using hs.symm))
    | pos => exact Or.inl (by simpa using hs.symm)
    | neg => exact Or.inr (by simpa using hs.symm)

/-- The complete bipartite incidence constraint matrix `Matrix.bipartiteIncidence (Fin n) (Fin K) ℝ`
of `clusteringPolytope n K` is totally unimodular in the sense of `\label{def:TU}`. -/
theorem bipartiteConstraintMatrix_isTotallyUnimodular (n K : ℕ) :
    IsTotallyUnimodularPaper (Matrix.bipartiteIncidence (Fin n) (Fin K) ℝ) :=
  isTotallyUnimodularPaper_iff_isTotallyUnimodular.mpr
    (Matrix.bipartiteIncidence_isTotallyUnimodular (Fin n) (Fin K) ℝ)

/-- Every row submatrix of `Matrix.bipartiteIncidence (Fin n) (Fin K) ℝ` (in particular after
deleting any redundant constraint row, as in the proof of `\label{lem:form-H}`) remains totally
unimodular in the sense of `\label{def:TU}`. -/
theorem bipartiteConstraintMatrix_submatrix_isTotallyUnimodular {n K r : ℕ}
    (row : Fin r → Fin n ⊕ Fin K) :
    IsTotallyUnimodularPaper
      ((Matrix.bipartiteIncidence (Fin n) (Fin K) ℝ).submatrix row id) :=
  isTotallyUnimodularPaper_iff_isTotallyUnimodular.mpr
    ((Matrix.bipartiteIncidence_isTotallyUnimodular (Fin n) (Fin K) ℝ).submatrix row id)

/-- Characterization of `clusteringPolytope n K` via `Matrix.bipartiteIncidence (Fin n) (Fin K) ℝ`
acting on vectorized `H`. -/
theorem mem_clusteringPolytope_iff_bipartiteIncidence_mulVec {n K : ℕ}
    {H : Matrix (Fin n) (Fin K) ℝ} :
    H ∈ clusteringPolytope n K ↔
      (∀ i k, 0 ≤ H i k) ∧
        Matrix.bipartiteIncidence (Fin n) (Fin K) ℝ *ᵥ (fun p ↦ H p.1 p.2) =
          Sum.elim (fun _ : Fin n ↦ (1 : ℝ)) (fun _ : Fin K ↦ ((n / K : ℕ) : ℝ)) := by
  rw [mem_clusteringPolytope_iff, Matrix.bipartiteIncidence_mulVec]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hrow, hcol⟩
    ext v
    cases v with
    | inl i => simpa using hrow i
    | inr k => simpa using hcol k
  · intro heq
    exact ⟨fun i ↦ congrFun heq (Sum.inl i), fun k ↦ congrFun heq (Sum.inr k)⟩

end TotalUnimodularity

/-! ### Minimum-Cost Assignment Problem -/

section MinimumCostAssignmentProblem

/-- Feasibility predicate for the minimum-cost `π`-assignment problem on
`completeBipartiteGraph (Fin n) (Fin K)`: `G` is a spanning subgraph whose
left vertices `Sum.inl i` each have degree `1` and whose right vertices `Sum.inr k` have degree
`π k`. -/
def IsMcapFeasibleSubgraph {n K : ℕ} (π : Fin K → ℕ)
    (G : (completeBipartiteGraph (Fin n) (Fin K)).Subgraph) : Prop :=
  let _ := Classical.propDecidable
  G.IsSpanning ∧
    (∀ i : Fin n, G.degree (Sum.inl i) = 1) ∧
    (∀ k : Fin K, G.degree (Sum.inr k) = π k)

/-- Definitional unfolding of `IsMcapFeasibleSubgraph`. -/
theorem isMcapFeasibleSubgraph_def {n K : ℕ} (π : Fin K → ℕ)
    (G : (completeBipartiteGraph (Fin n) (Fin K)).Subgraph) :
    IsMcapFeasibleSubgraph π G =
      (let _ := Classical.propDecidable
      G.IsSpanning ∧
        (∀ i : Fin n, G.degree (Sum.inl i) = 1) ∧
        (∀ k : Fin K, G.degree (Sum.inr k) = π k)) := by
  rfl

/-- Characterization of `IsMcapFeasibleSubgraph`. -/
theorem isMcapFeasibleSubgraph_iff {n K : ℕ} {π : Fin K → ℕ}
    {G : (completeBipartiteGraph (Fin n) (Fin K)).Subgraph} :
    IsMcapFeasibleSubgraph π G ↔
      let _ := Classical.propDecidable
      G.IsSpanning ∧
        (∀ i : Fin n, G.degree (Sum.inl i) = 1) ∧
        (∀ k : Fin K, G.degree (Sum.inr k) = π k) := by
  rfl

/-- Characterization of `IsMcapFeasibleSubgraph` for any decidable subgraph instance. -/
theorem isMcapFeasibleSubgraph_iff_decidable {n K : ℕ} {π : Fin K → ℕ}
    {G : (completeBipartiteGraph (Fin n) (Fin K)).Subgraph}
    [DecidableRel G.Adj] [DecidablePred (· ∈ G.verts)] :
    IsMcapFeasibleSubgraph π G ↔
      G.IsSpanning ∧
        (∀ i : Fin n, G.degree (Sum.inl i) = 1) ∧
        (∀ k : Fin K, G.degree (Sum.inr k) = π k) := by
  rw [isMcapFeasibleSubgraph_def]
  simp only [SimpleGraph.Subgraph.degree]
  convert Iff.rfl

/-- Total edge cost of a subgraph `G` of `completeBipartiteGraph (Fin n) (Fin K)` with cost matrix
`C : Matrix (Fin n) (Fin K) ℝ`. -/
noncomputable def mcapSubgraphCost {n K : ℕ} (C : Matrix (Fin n) (Fin K) ℝ)
    (G : (completeBipartiteGraph (Fin n) (Fin K)).Subgraph) : ℝ :=
  let _ := Classical.propDecidable
  ∑ i : Fin n, ∑ k : Fin K, if G.Adj (Sum.inl i) (Sum.inr k) then C i k else 0

/-- Definitional unfolding of `mcapSubgraphCost`. -/
theorem mcapSubgraphCost_def {n K : ℕ} (C : Matrix (Fin n) (Fin K) ℝ)
    (G : (completeBipartiteGraph (Fin n) (Fin K)).Subgraph) :
    mcapSubgraphCost C G =
      let _ := Classical.propDecidable
      ∑ i : Fin n, ∑ k : Fin K, if G.Adj (Sum.inl i) (Sum.inr k) then C i k else 0 := by
  rfl

/-- Evaluation of `mcapSubgraphCost` when `G.Adj` is decidable. -/
theorem mcapSubgraphCost_eq_sum {n K : ℕ} (C : Matrix (Fin n) (Fin K) ℝ)
    (G : (completeBipartiteGraph (Fin n) (Fin K)).Subgraph) [DecidableRel G.Adj] :
    mcapSubgraphCost C G =
      ∑ i : Fin n, ∑ k : Fin K, if G.Adj (Sum.inl i) (Sum.inr k) then C i k else 0 := by
  rw [mcapSubgraphCost_def]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hadj : G.Adj (Sum.inl i) (Sum.inr k)
  · simp [hadj]
  · simp [hadj]

/-- Optimality predicate for the minimum-cost `π`-assignment problem. -/
def IsMcapOptimalSubgraph {n K : ℕ} (π : Fin K → ℕ) (C : Matrix (Fin n) (Fin K) ℝ)
    (G : (completeBipartiteGraph (Fin n) (Fin K)).Subgraph) : Prop :=
  IsMcapFeasibleSubgraph π G ∧
    ∀ G', IsMcapFeasibleSubgraph π G' → mcapSubgraphCost C G ≤ mcapSubgraphCost C G'

/-- Definitional unfolding of `IsMcapOptimalSubgraph`. -/
theorem isMcapOptimalSubgraph_def {n K : ℕ} (π : Fin K → ℕ) (C : Matrix (Fin n) (Fin K) ℝ)
    (G : (completeBipartiteGraph (Fin n) (Fin K)).Subgraph) :
    IsMcapOptimalSubgraph π C G =
      (IsMcapFeasibleSubgraph π G ∧
        ∀ G', IsMcapFeasibleSubgraph π G' → mcapSubgraphCost C G ≤ mcapSubgraphCost C G') := by
  rfl

/-- Characterization of `IsMcapOptimalSubgraph`. -/
@[simp, grind =]
theorem isMcapOptimalSubgraph_iff {n K : ℕ} {π : Fin K → ℕ} {C : Matrix (Fin n) (Fin K) ℝ}
    {G : (completeBipartiteGraph (Fin n) (Fin K)).Subgraph} :
    IsMcapOptimalSubgraph π C G ↔
      IsMcapFeasibleSubgraph π G ∧
        ∀ G', IsMcapFeasibleSubgraph π G' → mcapSubgraphCost C G ≤ mcapSubgraphCost C G' := by
  rfl

/-- Spanning bipartite subgraph of `completeBipartiteGraph (Fin n) (Fin K)` associated to an
assignment `f : Fin n → Fin K`, joining `Sum.inl i` to `Sum.inr (f i)`. -/
def mcapSubgraphOfAssign {n K : ℕ} (f : Fin n → Fin K) :
    (completeBipartiteGraph (Fin n) (Fin K)).Subgraph where
  verts := Set.univ
  Adj u v := match u, v with
    | Sum.inl i, Sum.inr k => f i = k
    | Sum.inr k, Sum.inl i => f i = k
    | _, _ => False
  adj_sub {u v} h := by
    cases u <;> cases v <;> simp_all
  edge_vert {u _} _ := Set.mem_univ u
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩

/-- Vertex set of `mcapSubgraphOfAssign f`. -/
@[simp, grind =]
theorem mcapSubgraphOfAssign_verts {n K : ℕ} (f : Fin n → Fin K) :
    (mcapSubgraphOfAssign f).verts = Set.univ := by
  rfl

/-- Adjacency between a left vertex and a right vertex in `mcapSubgraphOfAssign f`. -/
@[simp, grind =]
theorem mcapSubgraphOfAssign_adj_inl_inr {n K : ℕ} (f : Fin n → Fin K)
    (i : Fin n) (k : Fin K) :
    (mcapSubgraphOfAssign f).Adj (Sum.inl i) (Sum.inr k) ↔ f i = k := by
  rfl

/-- Adjacency between a right vertex and a left vertex in `mcapSubgraphOfAssign f`. -/
@[simp, grind =]
theorem mcapSubgraphOfAssign_adj_inr_inl {n K : ℕ} (f : Fin n → Fin K)
    (k : Fin K) (i : Fin n) :
    (mcapSubgraphOfAssign f).Adj (Sum.inr k) (Sum.inl i) ↔ f i = k := by
  rfl

private instance instDecidableRelMcapSubgraphOfAssign {n K : ℕ} (f : Fin n → Fin K) :
    DecidableRel (mcapSubgraphOfAssign f).Adj := fun u v ↦
  match u, v with
  | Sum.inl i, Sum.inr k => inferInstanceAs (Decidable (f i = k))
  | Sum.inr k, Sum.inl i => inferInstanceAs (Decidable (f i = k))
  | Sum.inl _, Sum.inl _ => inferInstanceAs (Decidable False)
  | Sum.inr _, Sum.inr _ => inferInstanceAs (Decidable False)

private instance instDecidablePredMcapSubgraphOfAssignVerts {n K : ℕ} (f : Fin n → Fin K) :
    DecidablePred (· ∈ (mcapSubgraphOfAssign f).verts) := fun _ ↦
  inferInstanceAs (Decidable True)

/-- The cost of `mcapSubgraphOfAssign f` equals `assignmentCost (fun i k ↦ C i k) f`. -/
theorem mcapSubgraphCost_mcapSubgraphOfAssign {n K : ℕ} (C : Matrix (Fin n) (Fin K) ℝ)
    (f : Fin n → Fin K) :
    mcapSubgraphCost C (mcapSubgraphOfAssign f) = assignmentCost (fun i k ↦ C i k) f := by
  rw [mcapSubgraphCost_eq_sum]
  simp only [mcapSubgraphOfAssign_adj_inl_inr, assignmentCost_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_ite_eq]
  simp

private theorem degree_inr_mcapSubgraphOfAssign {n K : ℕ} (f : Fin n → Fin K) (k : Fin K) :
    (mcapSubgraphOfAssign f).degree (Sum.inr k) = (Finset.univ.filter fun i ↦ f i = k).card := by
  classical
  rw [SimpleGraph.Subgraph.degree]
  let e : (mcapSubgraphOfAssign f).neighborSet (Sum.inr k) ≃ {i : Fin n // f i = k} :=
    { toFun := fun ⟨u, hu⟩ ↦ match u, hu with
        | Sum.inl i, hi => ⟨i, hi⟩
        | Sum.inr _, h => False.elim h
      invFun := fun ⟨i, hi⟩ ↦ ⟨Sum.inl i, hi⟩
      left_inv := fun ⟨u, hu⟩ ↦ match u, hu with
        | Sum.inl _, _ => rfl
        | Sum.inr _, h => False.elim h
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Fintype.card_congr e, Fintype.card_subtype]

private theorem isMcapFeasibleSubgraph_mcapSubgraphOfAssign_iff {n K : ℕ} (π : Fin K → ℕ)
    (f : Fin n → Fin K) :
    IsMcapFeasibleSubgraph π (mcapSubgraphOfAssign f) ↔ IsFeasibleAssignment π f := by
  rw [isMcapFeasibleSubgraph_iff_decidable, isFeasibleAssignment_iff]
  refine ⟨fun ⟨_, _, hright⟩ k ↦ ?_, fun hf ↦ ⟨fun _ ↦ Set.mem_univ _, fun i ↦ ?_, fun k ↦ ?_⟩⟩
  · simpa only [degree_inr_mcapSubgraphOfAssign] using hright k
  · rw [SimpleGraph.Subgraph.degree_eq_one_iff_existsUnique_adj]
    refine ⟨Sum.inr (f i), rfl, fun w hw ↦ ?_⟩
    cases w with
    | inl _ => exact False.elim hw
    | inr k => exact congrArg Sum.inr ((mcapSubgraphOfAssign_adj_inl_inr f i k).mp hw).symm
  · simpa only [degree_inr_mcapSubgraphOfAssign] using hf k

private theorem exists_assign_eq_of_isMcapFeasibleSubgraph {n K : ℕ} {π : Fin K → ℕ}
    {G : (completeBipartiteGraph (Fin n) (Fin K)).Subgraph}
    (hG : IsMcapFeasibleSubgraph π G) :
    ∃ f : Fin n → Fin K, G = mcapSubgraphOfAssign f := by
  classical
  rw [isMcapFeasibleSubgraph_iff_decidable] at hG
  obtain ⟨hspan, hleft, _⟩ := hG
  have hex : ∀ i : Fin n, ∃! k : Fin K, G.Adj (Sum.inl i) (Sum.inr k) := fun i ↦ by
    obtain ⟨w, hw, huniq⟩ :=
      SimpleGraph.Subgraph.degree_eq_one_iff_existsUnique_adj.mp (hleft i)
    cases w with
    | inl j =>
      have hadj := G.adj_sub hw
      simp at hadj
    | inr k =>
      refine ⟨k, hw, fun k' hk' ↦ ?_⟩
      have hweq := huniq (Sum.inr k') hk'
      injection hweq
  choose f hf huniq using hex
  refine ⟨f, ?_⟩
  ext u v
  · simp [hspan.verts_eq_univ]
  · cases u with
    | inl i =>
      cases v with
      | inl j =>
        refine ⟨fun hadj ↦ ?_, False.elim⟩
        have hcb := G.adj_sub hadj
        simp at hcb
      | inr k =>
        rw [mcapSubgraphOfAssign_adj_inl_inr]
        exact ⟨fun hadj ↦ (huniq i k hadj).symm, fun hfk ↦ hfk ▸ hf i⟩
    | inr k =>
      cases v with
      | inl i =>
        rw [G.adj_comm, mcapSubgraphOfAssign_adj_inr_inl]
        exact ⟨fun hadj ↦ (huniq i k hadj).symm, fun hfk ↦ hfk ▸ hf i⟩
      | inr l =>
        refine ⟨fun hadj ↦ ?_, False.elim⟩
        have hcb := G.adj_sub hadj
        simp at hcb

/-- Equivalence between feasible MCAP subgraphs on `completeBipartiteGraph (Fin n) (Fin K)` and
feasible `π`-assignments `Fin n → Fin K`. -/
theorem isMcapFeasibleSubgraph_iff_exists_isFeasibleAssignment {n K : ℕ} {π : Fin K → ℕ}
    {G : (completeBipartiteGraph (Fin n) (Fin K)).Subgraph} :
    IsMcapFeasibleSubgraph π G ↔
      ∃ f : Fin n → Fin K, IsFeasibleAssignment π f ∧ G = mcapSubgraphOfAssign f := by
  constructor
  · intro hG
    obtain ⟨f, rfl⟩ := exists_assign_eq_of_isMcapFeasibleSubgraph hG
    exact ⟨f, (isMcapFeasibleSubgraph_mcapSubgraphOfAssign_iff π f).mp hG, rfl⟩
  · rintro ⟨f, hf, rfl⟩
    exact (isMcapFeasibleSubgraph_mcapSubgraphOfAssign_iff π f).mpr hf

/-- Equivalence between optimal MCAP subgraphs on `completeBipartiteGraph (Fin n) (Fin K)` and
optimal `π`-assignments `Fin n → Fin K`. -/
theorem isMcapOptimalSubgraph_iff_exists_isOptimalAssignment {n K : ℕ} {π : Fin K → ℕ}
    {C : Matrix (Fin n) (Fin K) ℝ}
    {G : (completeBipartiteGraph (Fin n) (Fin K)).Subgraph} :
    IsMcapOptimalSubgraph π C G ↔
      ∃ f : Fin n → Fin K,
        IsOptimalAssignment π (fun i k ↦ C i k) f ∧ G = mcapSubgraphOfAssign f := by
  constructor
  · rintro ⟨hG_feas, hG_min⟩
    obtain ⟨f, hf_feas, rfl⟩ := isMcapFeasibleSubgraph_iff_exists_isFeasibleAssignment.mp hG_feas
    refine ⟨f, isOptimalAssignment_iff.mpr ⟨hf_feas, fun g hg_feas ↦ ?_⟩, rfl⟩
    have hg_sub : IsMcapFeasibleSubgraph π (mcapSubgraphOfAssign g) :=
      isMcapFeasibleSubgraph_iff_exists_isFeasibleAssignment.mpr ⟨g, hg_feas, rfl⟩
    have hle := hG_min (mcapSubgraphOfAssign g) hg_sub
    simpa only [mcapSubgraphCost_mcapSubgraphOfAssign] using hle
  · rintro ⟨f, hf_opt, rfl⟩
    obtain ⟨hf_feas, hf_min⟩ := isOptimalAssignment_iff.mp hf_opt
    refine ⟨isMcapFeasibleSubgraph_iff_exists_isFeasibleAssignment.mpr ⟨f, hf_feas, rfl⟩, ?_⟩
    intro G' hG'
    obtain ⟨g, hg_feas, rfl⟩ := isMcapFeasibleSubgraph_iff_exists_isFeasibleAssignment.mp hG'
    simpa only [mcapSubgraphCost_mcapSubgraphOfAssign] using hf_min g hg_feas

/-- Equivalence between `ppmProjection C` and optimal subgraphs of the
balanced minimum-cost assignment problem with cost `-C` and uniform capacities `n / K`. -/
theorem ppmProjection_iff_exists_isMcapOptimalSubgraph {n K : ℕ}
    {C H : Matrix (Fin n) (Fin K) ℝ} :
    H ∈ ppmProjection C ↔
      let _ := Classical.propDecidable
      ∃ G : (completeBipartiteGraph (Fin n) (Fin K)).Subgraph,
        IsMcapOptimalSubgraph (fun _ ↦ n / K) (-C) G ∧
          ∀ i k, H i k = if G.Adj (Sum.inl i) (Sum.inr k) then 1 else 0 := by
  classical
  rw [mem_ppmProjection_iff_isOptimalAssignment]
  constructor
  · rintro ⟨f, hf_opt, rfl⟩
    refine ⟨mcapSubgraphOfAssign f, ?_, fun i k ↦ by simp [assignmentMatrix_apply]⟩
    refine isMcapOptimalSubgraph_iff_exists_isOptimalAssignment.mpr ⟨f, ?_, rfl⟩
    simpa [Matrix.neg_apply] using hf_opt
  · rintro ⟨G, hG_opt, hH_eq⟩
    obtain ⟨f, hf_opt, rfl⟩ :=
      isMcapOptimalSubgraph_iff_exists_isOptimalAssignment.mp hG_opt
    refine ⟨f, ?_, ?_⟩
    · simpa [Matrix.neg_apply] using hf_opt
    · ext i k
      have hk := hH_eq i k
      simpa [assignmentMatrix_apply] using hk

/-- Constructive `O(K^2 n log n)` MCAP-based realization of `ppmProjection C` via
`solvePpmProjection`. -/
theorem solvePpmProjection_isMcapOptimalSubgraph {n K : ℕ} (hK : 0 < K) (hdvd : K ∣ n)
    (C : Matrix (Fin n) (Fin K) ℝ) :
    let _ := Classical.propDecidable
    let sol := solvePpmProjection hK C
    (∃ G : (completeBipartiteGraph (Fin n) (Fin K)).Subgraph,
      IsMcapOptimalSubgraph (fun _ ↦ n / K) (-C) G ∧
        ∀ i k, sol.1 i k = if G.Adj (Sum.inl i) (Sum.inr k) then 1 else 0) ∧
      sol.2.2 ≤ 32 * K ^ 2 * n * (Nat.log 2 (n + 2) + 1) := by
  obtain ⟨hmem, hsteps⟩ := solvePpmProjection_spec hK hdvd C
  exact ⟨ppmProjection_iff_exists_isMcapOptimalSubgraph.mp hmem, hsteps⟩

end MinimumCostAssignmentProblem

/-! ### Counterexamples to Literal Lemma `lem:contra` When `p < q` -/

section LemmaContraCounterexample

private def contraStarAssign (i : Fin 16) : Fin 2 :=
  if i.val < 8 then 0 else 1

private def contraSwapAssign (i : Fin 16) : Fin 2 :=
  if i.val = 0 then 1 else if i.val = 8 then 0 else if i.val < 8 then 0 else 1

private def contraHstar : Matrix (Fin 16) (Fin 2) ℝ :=
  assignmentMatrix contraStarAssign

private def contraH : Matrix (Fin 16) (Fin 2) ℝ :=
  assignmentMatrix contraSwapAssign

private theorem contraStarAssign_feasible :
    IsFeasibleAssignment (fun _ ↦ 16 / 2) contraStarAssign := by
  rw [isFeasibleAssignment_iff]
  intro k
  fin_cases k <;> decide

private theorem contraSwapAssign_feasible :
    IsFeasibleAssignment (fun _ ↦ 16 / 2) contraSwapAssign := by
  rw [isFeasibleAssignment_iff]
  intro k
  fin_cases k <;> decide

private theorem contraHstar_mem_balanced :
    contraHstar ∈ balancedClusteringMatrices 16 2 := by
  rw [← discreteFeasibleSet_eq_balancedClusteringMatrices]
  exact mem_discreteFeasibleSet_iff_exists_isFeasibleAssignment.mpr
    ⟨contraStarAssign, contraStarAssign_feasible, rfl⟩

private theorem contraH_mem_discrete :
    contraH ∈ discreteFeasibleSet 16 2 :=
  mem_discreteFeasibleSet_iff_exists_isFeasibleAssignment.mpr
    ⟨contraSwapAssign, contraSwapAssign_feasible, rfl⟩

private theorem one_isPermutationMatrix_two :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).IsPermutationMatrix :=
  (Matrix.isPermutationMatrix_def _).mpr ⟨1, Matrix.permMatrix_one.symm⟩

private theorem norm_contraH_sub_contraHstar_mul_one :
    ‖contraH - contraHstar * (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 2 := by
  have hsq : ‖contraH - contraHstar * (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ ^ 2 = 4 := by
    rw [Matrix.mul_one, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    have hterm : ∀ i : Fin 16,
        ∑ k : Fin 2, (contraH - contraHstar) i k * (contraH - contraHstar) i k =
          if i = 0 ∨ i = 8 then (2 : ℝ) else 0 := fun i ↦ by
      rw [Fin.sum_univ_two]
      simp only [Matrix.sub_apply, contraH, contraHstar, assignmentMatrix_apply,
        contraSwapAssign, contraStarAssign]
      by_cases h0 : i = 0
      · subst h0; norm_num
      · by_cases h8 : i = 8
        · subst h8; norm_num
        · have hv0 : i.val ≠ 0 := fun hv ↦ h0 (Fin.ext hv)
          have hv8 : i.val ≠ 8 := fun hv ↦ h8 (Fin.ext hv)
          simp [h0, h8, hv0, hv8]
    simp_rw [hterm]
    have h08 : (0 : Fin 16) ≠ 8 := by decide
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (0 : Fin 16)),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨h08.symm, Finset.mem_univ (8 : Fin 16)⟩)]
    have hrest : ∑ i ∈ (Finset.univ.erase (0 : Fin 16)).erase 8,
        (if i = 0 ∨ i = 8 then (2 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi8 : i ≠ 8 := (Finset.mem_erase.mp hi).1
      have hi0 : i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
      simp [hi0, hi8]
    rw [hrest]
    norm_num
  nlinarith [norm_nonneg (contraH - contraHstar * (1 : Matrix (Fin 2) (Fin 2) ℝ))]

private theorem half_lt_inv_sqrt_two : (1 / 2 : ℝ) < 1 / Real.sqrt 2 := by
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  exact div_lt_div_of_pos_left one_pos hsqrt_pos hsqrt_lt

private theorem lem_contra_rhs_neg_of_zero_noise {p q : ℝ} (hpq : p < q)
    {A : Matrix (Fin 16) (Fin 16) ℝ} (hΔ : A = expectedSbmMatrix p q contraHstar) :
    (4 * (1 / 2 : ℝ) * (16 : ℝ) / Real.sqrt 2 * (p - q) +
        Matrix.spectralNorm (A - expectedSbmMatrix p q contraHstar)) *
      ‖contraH - contraHstar * (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ <
      ‖A * (contraH - contraHstar * (1 : Matrix (Fin 2) (Fin 2) ℝ))‖ := by
  have hspec : Matrix.spectralNorm (A - expectedSbmMatrix p q contraHstar) = 0 := by
    rw [hΔ, sub_self, Matrix.spectralNorm_zero]
  rw [hspec, add_zero, norm_contraH_sub_contraHstar_mul_one]
  have hpq_neg : p - q < 0 := sub_neg.mpr hpq
  have hlhs_neg : (4 * (1 / 2 : ℝ) * (16 : ℝ) / Real.sqrt 2 * (p - q)) * 2 < 0 := by
    have hcoef_pos : 0 < 4 * (1 / 2 : ℝ) * (16 : ℝ) / Real.sqrt 2 := by positivity
    nlinarith [mul_neg_of_pos_of_neg hcoef_pos hpq_neg]
  exact hlhs_neg.trans_le (norm_nonneg _)

/-- **Deterministic counterexample to literal `\label{lem:contra}` when `p < q`**: taking
`n = 16`, `K = 2`, `p = 1 / 4 < q = 1 / 2`, balanced `H*`, `Q = 1`, `H` swapping vertices `0`
and `8`, `ε = 1 / 2 ∈ (0, 1 / √2)`, and `A = E[A]` (`Δ = 0`), we have
`‖H - H* Q‖_F = 2 ≤ ε √16`, yet the literal `(p - q)` bound of `\label{lem:contra}` fails. -/
theorem lem_contra_false_of_lt_deterministic :
    ∃ (p q ε : ℝ) (A : Matrix (Fin 16) (Fin 16) ℝ)
      (Hstar H : Matrix (Fin 16) (Fin 2) ℝ) (Q : Matrix (Fin 2) (Fin 2) ℝ),
      p ∈ Set.Icc (0 : ℝ) 1 ∧ q ∈ Set.Icc (0 : ℝ) 1 ∧ p < q ∧
      Hstar ∈ balancedClusteringMatrices 16 2 ∧
      H ∈ discreteFeasibleSet 16 2 ∧
      Q.IsPermutationMatrix ∧
      0 < ε ∧ ε < 1 / Real.sqrt 2 ∧
      ‖H - Hstar * Q‖ ≤ ε * Real.sqrt 16 ∧
      (4 * ε * (16 : ℝ) / Real.sqrt 2 * (p - q) +
        Matrix.spectralNorm (A - expectedSbmMatrix p q Hstar)) * ‖H - Hstar * Q‖ <
        ‖A * (H - Hstar * Q)‖ := by
  refine ⟨1 / 4, 1 / 2, 1 / 2, expectedSbmMatrix (1 / 4) (1 / 2) contraHstar, contraHstar,
    contraH, 1, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num,
    contraHstar_mem_balanced, contraH_mem_discrete, one_isPermutationMatrix_two, by norm_num,
    half_lt_inv_sqrt_two, ?_, lem_contra_rhs_neg_of_zero_noise (by norm_num) rfl⟩
  rw [norm_contraH_sub_contraHstar_mul_one, show (16 : ℝ) = 4 ^ 2 by norm_num,
    Real.sqrt_sq (by norm_num)]
  norm_num

/-- **Probability-`1` symmetric SBM counterexample to literal `\label{lem:contra}` when `p < q`**:
for `n = 16`, `K = 2`, `p = 0 < q = 1`, there exists a symmetric SBM probability space
`(Ω, P, H*, A)` (`IsSymmetricSBM P p q H* A`) on which, with probability `1`, there exist
`H ∈ discreteFeasibleSet 16 2`, permutation `Q`, and `ε ∈ (0, 1 / √2)` satisfying
`‖H - H* Q‖_F ≤ ε √16` while violating the literal `(p - q)` inequality of `\label{lem:contra}`. -/
theorem lem_contra_false_of_lt_sbm :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (p q : ℝ)
      (Hstar : Matrix (Fin 16) (Fin 2) ℝ) (A : Ω → Matrix (Fin 16) (Fin 16) ℝ),
      p < q ∧ IsSymmetricSBM P p q Hstar A ∧
      P.real {ω | ∃ H ∈ discreteFeasibleSet 16 2,
        ∃ Q : Matrix (Fin 2) (Fin 2) ℝ, Q.IsPermutationMatrix ∧
          ∃ ε : ℝ, 0 < ε ∧ ε < 1 / Real.sqrt 2 ∧
            ‖H - Hstar * Q‖ ≤ ε * Real.sqrt 16 ∧
            (4 * ε * (16 : ℝ) / Real.sqrt 2 * (p - q) +
              Matrix.spectralNorm (A ω - expectedSbmMatrix p q Hstar)) * ‖H - Hstar * Q‖ <
              ‖A ω * (H - Hstar * Q)‖} = 1 := by
  have hp : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hq : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨Ω, hM, P, A, hSBM⟩ :=
    exists_isSymmetricSBM (by decide : 2 ≤ 16) (by decide : 2 ≤ 2) hp hq
      contraHstar_mem_balanced
  have : IsProbabilityMeasure P := hSBM.isProbabilityMeasure
  refine ⟨Ω, hM, P, 0, 1, contraHstar, A, by norm_num, hSBM, ?_⟩
  have hae_entry : ∀ i j : Fin 16, ∀ᵐ ω ∂P, A ω i j = expectedSbmMatrix 0 1 contraHstar i j := by
    intro i j
    have hl := hSBM.hasLaw_entry i j
    rw [expectedSbmMatrix_apply_eq_ite 0 1 contraHstar_mem_balanced i j]
    rw [ae_iff]
    by_cases h1 : (contraHstar * contraHstarᵀ) i j = 1
    · simp only [h1, ↓reduceIte] at hl ⊢
      have hs : MeasurableSet {x : ℝ | x ≠ 0} := (measurableSet_singleton (0 : ℝ)).compl
      have hmeas : P {ω | A ω i j ≠ 0} =
          Ber((1 : ℝ), 0, ⟨0, hSBM.p_mem_Icc⟩) {x : ℝ | x ≠ 0} :=
        hl.measure_eq hs
      rw [hmeas]
      have h0 : (⟨0, hSBM.p_mem_Icc⟩ : unitInterval) = 0 := Subtype.ext rfl
      rw [h0, bernoulliMeasure_zero, Measure.dirac_apply' _ hs]
      simp
    · simp only [h1, ↓reduceIte] at hl ⊢
      have hs : MeasurableSet {x : ℝ | x ≠ 1} := (measurableSet_singleton (1 : ℝ)).compl
      have hmeas : P {ω | A ω i j ≠ 1} =
          Ber((1 : ℝ), 0, ⟨1, hSBM.q_mem_Icc⟩) {x : ℝ | x ≠ 1} :=
        hl.measure_eq hs
      rw [hmeas]
      have h1u : (⟨1, hSBM.q_mem_Icc⟩ : unitInterval) = 1 := Subtype.ext rfl
      rw [h1u, bernoulliMeasure_one, Measure.dirac_apply' _ hs]
      simp
  have hae_mat : ∀ᵐ ω ∂P, A ω = expectedSbmMatrix 0 1 contraHstar := by
    have hae_all : ∀ᵐ ω ∂P, ∀ i j : Fin 16, A ω i j = expectedSbmMatrix 0 1 contraHstar i j :=
      ae_all_iff.mpr fun i ↦ ae_all_iff.mpr fun j ↦ hae_entry i j
    exact hae_all.mono fun ω hω ↦ Matrix.ext hω
  let S : Set Ω := {ω | ∃ H ∈ discreteFeasibleSet 16 2,
    ∃ Q : Matrix (Fin 2) (Fin 2) ℝ, Q.IsPermutationMatrix ∧
      ∃ ε : ℝ, 0 < ε ∧ ε < 1 / Real.sqrt 2 ∧
        ‖H - contraHstar * Q‖ ≤ ε * Real.sqrt 16 ∧
        (4 * ε * (16 : ℝ) / Real.sqrt 2 * ((0 : ℝ) - 1) +
          Matrix.spectralNorm (A ω - expectedSbmMatrix 0 1 contraHstar)) *
            ‖H - contraHstar * Q‖ <
          ‖A ω * (H - contraHstar * Q)‖}
  have hae_mem : ∀ᵐ ω ∂P, ω ∈ S := by
    refine hae_mat.mono fun ω hω ↦ ?_
    refine ⟨contraH, contraH_mem_discrete, 1, one_isPermutationMatrix_two, 1 / 2, by norm_num,
      half_lt_inv_sqrt_two, ?_, lem_contra_rhs_neg_of_zero_noise (by norm_num) hω⟩
    rw [norm_contraH_sub_contraHstar_mul_one, show (16 : ℝ) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
    norm_num
  have hcompl_zero : P Sᶜ = 0 := ae_iff.mp hae_mem
  have hge_one : 1 ≤ P S := by
    have huniv : P Set.univ ≤ P S + P Sᶜ := by
      simpa only [Set.union_compl_self] using measure_union_le S Sᶜ
    rw [measure_univ, hcompl_zero, add_zero] at huniv
    exact huniv
  have hP_one : P S = 1 := le_antisymm prob_le_one hge_one
  change P.real S = 1
  rw [measureReal_def, hP_one, ENNReal.toReal_one]

end LemmaContraCounterexample

end Papers.arxiv_2106_05644
