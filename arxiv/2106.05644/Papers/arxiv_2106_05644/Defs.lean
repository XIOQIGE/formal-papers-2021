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

public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
public import PaperLib.Optimization.IntegerProgramming.BipartiteIncidence
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Definitions for Projected Power Method in the Symmetric Stochastic Block Model

This module introduces the core definitions from Sections 2–3 and Appendix A of
`arXiv:2106.05644v1` (Wang–Liu–Zhou–So):

- Clustering matrices (`clusteringMatrices`, `\mathbb{M}_{n,K}`), balanced clustering matrices
  (`balancedClusteringMatrices`, `\mathbb{H}_{n,K}`), discrete balanced feasible set
  (`discreteFeasibleSet`, `\mathcal{H}`), and balanced transportation polytope
  (`clusteringPolytope`, `\mathcal{P}`).
- Projected-power projection operator (`ppmProjection`, `\mathcal{T}`), permutation equivalence,
  and Algorithm 1 trajectories (`IsPpmTrajectory`).
- Symmetric Stochastic Block Model (`IsSymmetricSBM`), expected adjacency matrix
  (`expectedSbmMatrix`), logarithmic degree regime
  (`p = \alpha \log n / n`, `q = \beta \log n / n`),
  partial recovery initialization (`partialRecoveryCond`), and explicit threshold constants
  (`ppmTheta`, `ppmPhi`).

## Main declarations

- `Papers.arxiv_2106_05644.clusteringMatrices`
- `Papers.arxiv_2106_05644.balancedClusteringMatrices`
- `Papers.arxiv_2106_05644.discreteFeasibleSet`
- `Papers.arxiv_2106_05644.clusteringPolytope`
- `Papers.arxiv_2106_05644.ppmProjection`
- `Papers.arxiv_2106_05644.IsSymmetricSBM`
- `Papers.arxiv_2106_05644.expectedSbmMatrix`
- `Papers.arxiv_2106_05644.partialRecoveryCond`
- `Papers.arxiv_2106_05644.IsPpmTrajectory`
- `Papers.arxiv_2106_05644.ppmTheta`, `Papers.arxiv_2106_05644.ppmPhi`
- `Papers.arxiv_2106_05644.exists_isSymmetricSBM`

## Source correspondence

- `PPM.tex`, `\label{phi}`.

## Formalization Notes

None in the definitions collected in this module.
-/

public section

namespace Papers.arxiv_2106_05644

open Matrix MeasureTheory ProbabilityTheory Real
open scoped BigOperators Matrix.Norms.Frobenius ProbabilityTheory

/-! ### Clustering Matrices and Balanced Feasible Set -/

section ClusteringMatrices

/-- A partition-induced clustering matrix `H ∈ \mathbb{M}_{n,K}`: there exist pairwise disjoint
subsets `I k : Finset (Fin n)` covering `Finset.univ` such that `H i k = 1` if `i ∈ I k` and `0`
otherwise. -/
def clusteringMatrices (n K : ℕ) : Set (Matrix (Fin n) (Fin K) ℝ) :=
  {H | ∃ I : Fin K → Finset (Fin n),
    (∀ k l, k ≠ l → Disjoint (I k) (I l)) ∧
    (Finset.univ.biUnion I = Finset.univ) ∧
    (∀ i k, H i k = if i ∈ I k then 1 else 0)}

/-- Definitional unfolding of `clusteringMatrices`. -/
theorem clusteringMatrices_def (n K : ℕ) :
    clusteringMatrices n K =
      {H | ∃ I : Fin K → Finset (Fin n),
        (∀ k l, k ≠ l → Disjoint (I k) (I l)) ∧
        (Finset.univ.biUnion I = Finset.univ) ∧
        (∀ i k, H i k = if i ∈ I k then 1 else 0)} := by
  rfl

/-- Membership characterization for `clusteringMatrices`. -/
@[simp, grind =]
theorem mem_clusteringMatrices_iff {n K : ℕ} {H : Matrix (Fin n) (Fin K) ℝ} :
    H ∈ clusteringMatrices n K ↔
      ∃ I : Fin K → Finset (Fin n),
        (∀ k l, k ≠ l → Disjoint (I k) (I l)) ∧
        (Finset.univ.biUnion I = Finset.univ) ∧
        (∀ i k, H i k = if i ∈ I k then 1 else 0) := by
  rfl

/-- A balanced clustering matrix `H ∈ \mathbb{H}_{n,K}`: a clustering matrix whose communities
all have equal cardinality `m = n / K`. -/
def balancedClusteringMatrices (n K : ℕ) : Set (Matrix (Fin n) (Fin K) ℝ) :=
  {H | ∃ I : Fin K → Finset (Fin n),
    (∀ k l, k ≠ l → Disjoint (I k) (I l)) ∧
    (Finset.univ.biUnion I = Finset.univ) ∧
    (∀ k, (I k).card = n / K) ∧
    (∀ i k, H i k = if i ∈ I k then 1 else 0)}

/-- Definitional unfolding of `balancedClusteringMatrices`. -/
theorem balancedClusteringMatrices_def (n K : ℕ) :
    balancedClusteringMatrices n K =
      {H | ∃ I : Fin K → Finset (Fin n),
        (∀ k l, k ≠ l → Disjoint (I k) (I l)) ∧
        (Finset.univ.biUnion I = Finset.univ) ∧
        (∀ k, (I k).card = n / K) ∧
        (∀ i k, H i k = if i ∈ I k then 1 else 0)} := by
  rfl

/-- Membership characterization for `balancedClusteringMatrices`. -/
@[simp, grind =]
theorem mem_balancedClusteringMatrices_iff {n K : ℕ} {H : Matrix (Fin n) (Fin K) ℝ} :
    H ∈ balancedClusteringMatrices n K ↔
      ∃ I : Fin K → Finset (Fin n),
        (∀ k l, k ≠ l → Disjoint (I k) (I l)) ∧
        (Finset.univ.biUnion I = Finset.univ) ∧
        (∀ k, (I k).card = n / K) ∧
        (∀ i k, H i k = if i ∈ I k then 1 else 0) := by
  rfl

/-- Every balanced clustering matrix is a clustering matrix. -/
theorem balancedClusteringMatrices_subset {n K : ℕ} :
    balancedClusteringMatrices n K ⊆ clusteringMatrices n K := by
  rintro H ⟨I, hdisj, hunion, _, hH⟩
  exact ⟨I, hdisj, hunion, hH⟩

/-- The discrete balanced assignment set
`\mathcal{H} = \{H ∈ \{0,1\}^{n × K} : H 1_K = 1_n, H^T 1_n = m 1_K\}`. -/
def discreteFeasibleSet (n K : ℕ) : Set (Matrix (Fin n) (Fin K) ℝ) :=
  {H | (∀ i, ∑ k, H i k = 1) ∧
       (∀ k, ∑ i, H i k = ((n / K : ℕ) : ℝ)) ∧
       (∀ i k, H i k = 0 ∨ H i k = 1)}

/-- Definitional unfolding of `discreteFeasibleSet`. -/
theorem discreteFeasibleSet_def (n K : ℕ) :
    discreteFeasibleSet n K =
      {H | (∀ i, ∑ k, H i k = 1) ∧
           (∀ k, ∑ i, H i k = ((n / K : ℕ) : ℝ)) ∧
           (∀ i k, H i k = 0 ∨ H i k = 1)} := by
  rfl

/-- Membership characterization for `discreteFeasibleSet`. -/
@[simp, grind =]
theorem mem_discreteFeasibleSet_iff {n K : ℕ} {H : Matrix (Fin n) (Fin K) ℝ} :
    H ∈ discreteFeasibleSet n K ↔
      (∀ i, ∑ k, H i k = 1) ∧
      (∀ k, ∑ i, H i k = ((n / K : ℕ) : ℝ)) ∧
      (∀ i k, H i k = 0 ∨ H i k = 1) := by
  rfl

/-- The balanced transportation polytope
`\mathcal{P} = \{H ∈ \mathbb{R}^{n × K} : H 1_K = 1_n, H^T 1_n = m 1_K, H ≥ 0\}`. -/
def clusteringPolytope (n K : ℕ) : Set (Matrix (Fin n) (Fin K) ℝ) :=
  Matrix.transportationPolytope (fun _ : Fin n ↦ (1 : ℝ))
    (fun _ : Fin K ↦ ((n / K : ℕ) : ℝ))

/-- Definitional unfolding of `clusteringPolytope`. -/
theorem clusteringPolytope_def (n K : ℕ) :
    clusteringPolytope n K =
      Matrix.transportationPolytope (fun _ : Fin n ↦ (1 : ℝ))
        (fun _ : Fin K ↦ ((n / K : ℕ) : ℝ)) := by
  rfl

/-- Membership characterization for `clusteringPolytope`. -/
@[simp, grind =]
theorem mem_clusteringPolytope_iff {n K : ℕ} {H : Matrix (Fin n) (Fin K) ℝ} :
    H ∈ clusteringPolytope n K ↔
      (∀ i k, 0 ≤ H i k) ∧
      (∀ i, ∑ k, H i k = 1) ∧
      (∀ k, ∑ i, H i k = ((n / K : ℕ) : ℝ)) := by
  rw [clusteringPolytope_def, Matrix.mem_transportationPolytope_iff]

/-- Every matrix in `clusteringMatrices n K` is determined by a label assignment `Fin n → Fin K`. -/
theorem mem_clusteringMatrices_iff_exists_assign {n K : ℕ} {H : Matrix (Fin n) (Fin K) ℝ} :
    H ∈ clusteringMatrices n K ↔
      ∃ f : Fin n → Fin K, ∀ i k, H i k = if f i = k then 1 else 0 := by
  constructor
  · rintro ⟨I, hdisj, hunion, hH⟩
    have hex : ∀ i : Fin n, ∃ k : Fin K, i ∈ I k := fun i ↦ by
      have hi : i ∈ Finset.univ.biUnion I := hunion ▸ Finset.mem_univ i
      exact let ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hi; ⟨k, hk⟩
    choose f hf using hex
    refine ⟨f, fun i k ↦ ?_⟩
    rw [hH i k]
    by_cases hfk : f i = k
    · subst hfk; simp [hf i]
    · have hnot : i ∉ I k := fun hik ↦
        (Finset.disjoint_left.mp (hdisj _ _ hfk)) (hf i) hik
      simp [hfk, hnot]
  · rintro ⟨f, hf⟩
    refine ⟨fun k ↦ Finset.univ.filter fun i ↦ f i = k, ?_, ?_, ?_⟩
    · intro k l hkl
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      exact hkl (hi₁.symm.trans hi₂)
    · ext i
      simp
    · intro i k
      simp [hf i k]

/-- Every clustering matrix has `{0, 1}` entries and row sums equal to `1`. -/
theorem mem_clusteringMatrices_iff_zero_one_rowSum {n K : ℕ} {H : Matrix (Fin n) (Fin K) ℝ} :
    H ∈ clusteringMatrices n K ↔
      (∀ i, ∑ k, H i k = 1) ∧ (∀ i k, H i k = 0 ∨ H i k = 1) := by
  rw [mem_clusteringMatrices_iff_exists_assign]
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun i ↦ ?_, fun i k ↦ ?_⟩
    · simp [hf]
    · rw [hf i k]; split_ifs <;> simp
  · rintro ⟨hrow, h01⟩
    have hex : ∀ i : Fin n, ∃ k : Fin K, H i k = 1 := fun i ↦ by
      by_contra hno
      push Not at hno
      have hzero : ∀ k, H i k = 0 := fun k ↦ (h01 i k).resolve_right (hno k)
      have hsum := hrow i
      simp [hzero] at hsum
    choose f hf using hex
    refine ⟨f, fun i k ↦ ?_⟩
    by_cases hfk : f i = k
    · subst hfk; simp [hf i]
    · have hle : ∑ k' ∈ Finset.univ, H i k' ≥ H i (f i) + H i k := by
        have hsub : {f i, k} ⊆ Finset.univ := fun _ _ ↦ Finset.mem_univ _
        have hsum_le : ∑ k' ∈ ({f i, k} : Finset (Fin K)), H i k' ≤ ∑ k' ∈ Finset.univ, H i k' :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun k' _ _ ↦ by
            rcases h01 i k' with h | h <;> simp [h]
        simpa [Finset.sum_pair hfk] using hsum_le
      rw [hf i, hrow i] at hle
      rcases h01 i k with hk | hk
      · simp [hfk, hk]
      · linarith

/-- Equivalence between `H ∈ discreteFeasibleSet n K` and `H ∈ balancedClusteringMatrices n K`. -/
theorem discreteFeasibleSet_eq_balancedClusteringMatrices (n K : ℕ) :
    discreteFeasibleSet n K = balancedClusteringMatrices n K := by
  ext H
  rw [mem_discreteFeasibleSet_iff, mem_balancedClusteringMatrices_iff]
  constructor
  · rintro ⟨hrow, hcol, h01⟩
    have hclust : H ∈ clusteringMatrices n K :=
      mem_clusteringMatrices_iff_zero_one_rowSum.mpr ⟨hrow, h01⟩
    obtain ⟨I, hdisj, hunion, hH⟩ := mem_clusteringMatrices_iff.mp hclust
    refine ⟨I, hdisj, hunion, fun k ↦ ?_, hH⟩
    have hsum := hcol k
    have heq : ∑ i : Fin n, H i k = ((I k).card : ℝ) := by
      simp_rw [hH]
      simp [Finset.sum_ite_mem]
    rw [heq] at hsum
    exact Nat.cast_injective hsum
  · rintro ⟨I, hdisj, hunion, hcard, hH⟩
    have hclust : H ∈ clusteringMatrices n K :=
      mem_clusteringMatrices_iff.mpr ⟨I, hdisj, hunion, hH⟩
    obtain ⟨hrow, h01⟩ := mem_clusteringMatrices_iff_zero_one_rowSum.mp hclust
    refine ⟨hrow, fun k ↦ ?_, h01⟩
    simp_rw [hH]
    simp [Finset.sum_ite_mem, hcard k]

/-- For every `H ∈ clusteringMatrices n K`, the squared Frobenius norm equals `n`. -/
theorem frobenius_norm_sq_of_mem_clusteringMatrices {n K : ℕ}
    {H : Matrix (Fin n) (Fin K) ℝ} (hH : H ∈ clusteringMatrices n K) :
    ‖H‖ ^ 2 = n := by
  obtain ⟨hrow, h01⟩ := mem_clusteringMatrices_iff_zero_one_rowSum.mp hH
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  have hsq : ∀ i k, H i k * H i k = H i k := fun i k ↦ by
    rcases h01 i k with h | h <;> simp [h]
  simp_rw [hsq, hrow]
  simp

/-- For every `H ∈ clusteringMatrices n K`, `‖H‖ = √n`. -/
theorem frobenius_norm_of_mem_clusteringMatrices {n K : ℕ}
    {H : Matrix (Fin n) (Fin K) ℝ} (hH : H ∈ clusteringMatrices n K) :
    ‖H‖ = Real.sqrt n :=
  ((Real.sqrt_eq_iff_eq_sq (Nat.cast_nonneg n) (norm_nonneg H)).mpr
    (frobenius_norm_sq_of_mem_clusteringMatrices hH).symm).symm

/-- Every `H ∈ discreteFeasibleSet n K` has `‖H‖ = √n`. -/
theorem frobenius_norm_of_mem_discreteFeasibleSet {n K : ℕ}
    {H : Matrix (Fin n) (Fin K) ℝ} (hH : H ∈ discreteFeasibleSet n K) :
    ‖H‖ = Real.sqrt n := by
  rw [discreteFeasibleSet_eq_balancedClusteringMatrices] at hH
  exact frobenius_norm_of_mem_clusteringMatrices (balancedClusteringMatrices_subset hH)

/-- For `H ∈ discreteFeasibleSet n K`, `Hᵀ * H = m • 1`. -/
theorem transpose_mul_self_of_mem_discreteFeasibleSet {n K : ℕ}
    {H : Matrix (Fin n) (Fin K) ℝ} (hH : H ∈ discreteFeasibleSet n K) :
    Hᵀ * H = ((n / K : ℕ) : ℝ) • (1 : Matrix (Fin K) (Fin K) ℝ) := by
  rw [discreteFeasibleSet_eq_balancedClusteringMatrices] at hH
  obtain ⟨I, hdisj, _, hcard, hIk⟩ := mem_balancedClusteringMatrices_iff.mp hH
  ext k l
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hkl : k = l
  · subst hkl
    simp_rw [Matrix.transpose_apply, hIk]
    simp [Finset.sum_ite_mem, hcard k]
  · simp_rw [Matrix.transpose_apply, hIk]
    have hzero : ∀ i : Fin n,
        (if i ∈ I k then (1 : ℝ) else 0) * (if i ∈ I l then 1 else 0) = 0 := fun i ↦ by
      split_ifs with hk hl
      · exact False.elim ((Finset.disjoint_left.mp (hdisj k l hkl)) hk hl)
      · simp
      · simp
      · simp
    simp [hzero, hkl]

/-- For `H ∈ clusteringMatrices n K`, entries of `H * Hᵀ` are `1` iff rows agree and `0`
otherwise. -/
theorem mul_transpose_eq_one_or_zero {n K : ℕ} {H : Matrix (Fin n) (Fin K) ℝ}
    (hH : H ∈ clusteringMatrices n K) (i j : Fin n) :
    (H * Hᵀ) i j = 0 ∨ (H * Hᵀ) i j = 1 := by
  obtain ⟨f, hf⟩ := mem_clusteringMatrices_iff_exists_assign.mp hH
  have heq : (H * Hᵀ) i j = if f i = f j then 1 else 0 := by
    rw [Matrix.mul_apply]
    simp_rw [Matrix.transpose_apply, hf]
    by_cases hij : f i = f j
    · simp only [hij, ite_true]
      have h1 : ∀ k : Fin K,
          (if f j = k then (1 : ℝ) else 0) * (if f j = k then 1 else 0) =
            if f j = k then 1 else 0 := fun k ↦ by split_ifs <;> simp
      simp [h1]
    · simp only [hij, ite_false]
      have h0 : ∀ k : Fin K,
          (if f i = k then (1 : ℝ) else 0) * (if f j = k then 1 else 0) = 0 := fun k ↦ by
        split_ifs with h1 h2
        · exact False.elim (hij (h1.trans h2.symm))
        · simp
        · simp
        · simp
      simp [h0]
  rw [heq]; split_ifs <;> simp

/-- For `H ∈ clusteringMatrices n K` and a permutation matrix `Q`, `H * Q ∈ clusteringMatrices`. -/
theorem mul_perm_mem_clusteringMatrices {n K : ℕ} {H : Matrix (Fin n) (Fin K) ℝ}
    {Q : Matrix (Fin K) (Fin K) ℝ} (hH : H ∈ clusteringMatrices n K)
    (hQ : Q.IsPermutationMatrix) :
    H * Q ∈ clusteringMatrices n K := by
  obtain ⟨f, hf⟩ := mem_clusteringMatrices_iff_exists_assign.mp hH
  obtain ⟨σ, rfl⟩ := (Matrix.isPermutationMatrix_def Q).mp hQ
  refine mem_clusteringMatrices_iff_exists_assign.mpr ⟨σ ∘ f, fun i k ↦ ?_⟩
  rw [Matrix.mul_apply]
  have heq : ∑ r : Fin K, H i r * σ.permMatrix ℝ r k = σ.permMatrix ℝ (f i) k := by
    refine (Finset.sum_eq_single (f i) (fun r _ hr ↦ ?_)
      (fun h ↦ False.elim (h (Finset.mem_univ _)))).trans ?_
    · simp [hf i r, Ne.symm hr]
    · simp [hf i (f i)]
  rw [heq]
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, eq_comm]

/-- For `H ∈ discreteFeasibleSet n K` and a permutation matrix `Q`,
`H * Q ∈ discreteFeasibleSet`. -/
theorem mul_perm_mem_discreteFeasibleSet {n K : ℕ} {H : Matrix (Fin n) (Fin K) ℝ}
    {Q : Matrix (Fin K) (Fin K) ℝ} (hH : H ∈ discreteFeasibleSet n K)
    (hQ : Q.IsPermutationMatrix) :
    H * Q ∈ discreteFeasibleSet n K := by
  have hclust := mul_perm_mem_clusteringMatrices
    (balancedClusteringMatrices_subset
      ((discreteFeasibleSet_eq_balancedClusteringMatrices n K) ▸ hH))
    hQ
  obtain ⟨hrow, h01⟩ := mem_clusteringMatrices_iff_zero_one_rowSum.mp hclust
  obtain ⟨σ, rfl⟩ := (Matrix.isPermutationMatrix_def Q).mp hQ
  refine ⟨hrow, fun k ↦ ?_, h01⟩
  have hcol := (mem_discreteFeasibleSet_iff.mp hH).2.1 (σ.symm k)
  have heq : ∑ i : Fin n, (H * σ.permMatrix ℝ) i k = ∑ i : Fin n, H i (σ.symm k) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mul_apply]
    refine (Finset.sum_eq_single (σ.symm k) (fun r _ hr ↦ ?_)
      (fun h ↦ False.elim (h (Finset.mem_univ _)))).trans ?_
    · have hne : σ r ≠ k := fun h ↦ hr ((σ.symm_apply_eq.mpr h.symm).symm)
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hne]
    · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  rw [heq, hcol]

/-- Right multiplication by a permutation matrix preserves the Frobenius norm. -/
theorem frobenius_norm_mul_perm {n K : ℕ} (A : Matrix (Fin n) (Fin K) ℝ)
    {Q : Matrix (Fin K) (Fin K) ℝ} (hQ : Q.IsPermutationMatrix) :
    ‖A * Q‖ = ‖A‖ := by
  obtain ⟨σ, rfl⟩ := (Matrix.isPermutationMatrix_def Q).mp hQ
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hrow : ∀ k : Fin K, (A * σ.permMatrix ℝ) i k = A i (σ.symm k) := fun k ↦ by
    rw [Matrix.mul_apply]
    refine (Finset.sum_eq_single (σ.symm k) (fun r _ hr ↦ ?_)
      (fun h ↦ False.elim (h (Finset.mem_univ _)))).trans ?_
    · have hne : σ r ≠ k := fun h ↦ hr ((σ.symm_apply_eq.mpr h.symm).symm)
      simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hne]
    · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply]
  simp_rw [hrow]
  exact Fintype.sum_equiv σ.symm _ (fun k ↦ A i k * A i k) fun _ ↦ rfl

/-- When `0 < K` and `K ∣ n`, `discreteFeasibleSet n K` is nonempty. -/
theorem discreteFeasibleSet_nonempty {n K : ℕ} (hK : 0 < K) (hdvd : K ∣ n) :
    (discreteFeasibleSet n K).Nonempty := by
  obtain ⟨m, rfl⟩ := hdvd
  let f : Fin (K * m) → Fin K := fun i ↦ ⟨i.val / m, by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact False.elim (Nat.not_lt_zero _ i.isLt)
    · exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq i.isLt (Nat.mul_comm K m))⟩
  let H : Matrix (Fin (K * m)) (Fin K) ℝ := Matrix.of fun i k ↦ if f i = k then 1 else 0
  refine ⟨H, ?_, ?_, ?_⟩
  · intro i
    simp [H]
  · intro k
    have hdiv : (K * m) / K = m := Nat.mul_div_cancel_left m hK
    rw [hdiv]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [H]
    · have hcard : (Finset.univ.filter fun i : Fin (K * m) ↦ f i = k).card = m := by
        symm
        conv_lhs => rw [← Finset.card_fin m]
        refine Finset.card_bij
          (fun (j : Fin m) _ ↦ (⟨k.val * m + j.val, by
            have hk : k.val + 1 ≤ K := k.isLt
            nlinarith [j.isLt]⟩ : Fin (K * m)))
          ?_ ?_ ?_
        · intro j _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          ext
          change (k.val * m + j.val) / m = k.val
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt j.isLt, zero_add]
        · intro j₁ _ j₂ _ h
          ext
          have hval : k.val * m + j₁.val = k.val * m + j₂.val := congrArg Fin.val h
          omega
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          refine ⟨⟨i.val % m, Nat.mod_lt _ hm⟩, Finset.mem_univ _, ?_⟩
          ext
          have hq : i.val / m = k.val := congrArg Fin.val hi
          have hdm := Nat.div_add_mod i.val m
          rw [hq, mul_comm] at hdm
          dsimp
          exact hdm
      have hsum : ∑ i : Fin (K * m), H i k =
          ((Finset.univ.filter fun i : Fin (K * m) ↦ f i = k).card : ℝ) := by
        simp only [H, Matrix.of_apply, Finset.sum_boole]
      rw [hsum, hcard]
  · intro i k
    simp only [H, Matrix.of_apply]
    split_ifs <;> simp

/-- `discreteFeasibleSet n K` is finite. -/
theorem discreteFeasibleSet_finite (n K : ℕ) : (discreteFeasibleSet n K).Finite := by
  let emb : discreteFeasibleSet n K → (Fin n → Fin K → Bool) := fun H i k ↦ decide (H.1 i k = 1)
  have hinj : Function.Injective emb := by
    intro H₁ H₂ heq
    ext i k
    have h := congrFun (congrFun heq i) k
    simp only [emb] at h
    rcases (mem_discreteFeasibleSet_iff.mp H₁.2).2.2 i k with h1 | h1 <;>
      rcases (mem_discreteFeasibleSet_iff.mp H₂.2).2.2 i k with h2 | h2
    · rw [h1, h2]
    · simp [h1, h2] at h
    · simp [h1, h2] at h
    · rw [h1, h2]
  exact @Set.toFinite _ (discreteFeasibleSet n K) (Finite.of_injective emb hinj)

end ClusteringMatrices

/-! ### Projection Operator, Algorithm 1, and Threshold Constants -/

section ProjectionAndAlgorithm

/-- The projection operator `\mathcal{T}(C) = \arg\min \{\|H - C\|_F : H \in \mathcal{H}\}`. -/
def ppmProjection {n K : ℕ} (C : Matrix (Fin n) (Fin K) ℝ) :
    Set (Matrix (Fin n) (Fin K) ℝ) :=
  {H | H ∈ discreteFeasibleSet n K ∧ ∀ G ∈ discreteFeasibleSet n K, ‖H - C‖ ≤ ‖G - C‖}

/-- Definitional unfolding of `ppmProjection`. -/
theorem ppmProjection_def {n K : ℕ} (C : Matrix (Fin n) (Fin K) ℝ) :
    ppmProjection C =
      {H | H ∈ discreteFeasibleSet n K ∧ ∀ G ∈ discreteFeasibleSet n K, ‖H - C‖ ≤ ‖G - C‖} := by
  rfl

/-- Membership characterization for `ppmProjection`. -/
@[simp, grind =]
theorem mem_ppmProjection_iff {n K : ℕ} {C H : Matrix (Fin n) (Fin K) ℝ} :
    H ∈ ppmProjection C ↔
      H ∈ discreteFeasibleSet n K ∧ ∀ G ∈ discreteFeasibleSet n K, ‖H - C‖ ≤ ‖G - C‖ := by
  rfl

/-- Whenever `0 < K` and `K ∣ n`, `ppmProjection C` is nonempty for every matrix `C`. -/
theorem ppmProjection_nonempty {n K : ℕ} (hK : 0 < K) (hdvd : K ∣ n)
    (C : Matrix (Fin n) (Fin K) ℝ) :
    (ppmProjection C).Nonempty := by
  classical
  have hne : (discreteFeasibleSet n K).Nonempty := discreteFeasibleSet_nonempty hK hdvd
  let S : Finset (Matrix (Fin n) (Fin K) ℝ) := (discreteFeasibleSet_finite n K).toFinset
  have hSne : S.Nonempty := by rwa [Set.Finite.toFinset_nonempty]
  obtain ⟨H, hHS, hmin⟩ := S.exists_min_image (fun G ↦ ‖G - C‖) hSne
  refine ⟨H, (discreteFeasibleSet_finite n K).mem_toFinset.mp hHS, fun G hG ↦ ?_⟩
  exact hmin G ((discreteFeasibleSet_finite n K).mem_toFinset.mpr hG)

/-- Partial recovery initialization condition: `H₀ ∈ \mathbb{M}_{n,K}` and
`‖H₀ - H* Q‖_F ≤ θ √n` for some `K × K` permutation matrix `Q`. -/
def partialRecoveryCond {n K : ℕ} (H₀ Hstar : Matrix (Fin n) (Fin K) ℝ) (θ : ℝ) : Prop :=
  H₀ ∈ clusteringMatrices n K ∧
    ∃ Q : Matrix (Fin K) (Fin K) ℝ, Q.IsPermutationMatrix ∧ ‖H₀ - Hstar * Q‖ ≤ θ * Real.sqrt n

/-- Definitional unfolding of `partialRecoveryCond`. -/
theorem partialRecoveryCond_def {n K : ℕ} (H₀ Hstar : Matrix (Fin n) (Fin K) ℝ) (θ : ℝ) :
    partialRecoveryCond H₀ Hstar θ =
      (H₀ ∈ clusteringMatrices n K ∧
        ∃ Q : Matrix (Fin K) (Fin K) ℝ,
          Q.IsPermutationMatrix ∧ ‖H₀ - Hstar * Q‖ ≤ θ * Real.sqrt n) := by
  rfl

/-- Membership characterization for `partialRecoveryCond`. -/
@[simp, grind =]
theorem partialRecoveryCond_iff {n K : ℕ} {H₀ Hstar : Matrix (Fin n) (Fin K) ℝ} {θ : ℝ} :
    partialRecoveryCond H₀ Hstar θ ↔
      H₀ ∈ clusteringMatrices n K ∧
        ∃ Q : Matrix (Fin K) (Fin K) ℝ,
          Q.IsPermutationMatrix ∧ ‖H₀ - Hstar * Q‖ ≤ θ * Real.sqrt n := by
  rfl

/-- A trajectory `H : ℕ → Matrix (Fin n) (Fin K) ℝ` of Algorithm 1 (Projected Power Method): `H
0 = H₀`, `H 1 ∈ \mathcal{T}(H 0)`, and
`H (k + 1) ∈ \mathcal{T}(A H k)` for all `k ≥ 1`. -/
def IsPpmTrajectory {n K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H₀ : Matrix (Fin n) (Fin K) ℝ) (H : ℕ → Matrix (Fin n) (Fin K) ℝ) : Prop :=
  H 0 = H₀ ∧ H 1 ∈ ppmProjection (H 0) ∧ ∀ k ≥ 1, H (k + 1) ∈ ppmProjection (A * H k)

/-- Definitional unfolding of `IsPpmTrajectory`. -/
theorem isPpmTrajectory_def {n K : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (H₀ : Matrix (Fin n) (Fin K) ℝ) (H : ℕ → Matrix (Fin n) (Fin K) ℝ) :
    IsPpmTrajectory A H₀ H =
      (H 0 = H₀ ∧ H 1 ∈ ppmProjection (H 0) ∧ ∀ k ≥ 1, H (k + 1) ∈ ppmProjection (A * H k)) := by
  rfl

/-- Characterization of `IsPpmTrajectory`. -/
@[simp, grind =]
theorem isPpmTrajectory_iff {n K : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {H₀ : Matrix (Fin n) (Fin K) ℝ} {H : ℕ → Matrix (Fin n) (Fin K) ℝ} :
    IsPpmTrajectory A H₀ H ↔
      H 0 = H₀ ∧ H 1 ∈ ppmProjection (H 0) ∧ ∀ k ≥ 1, H (k + 1) ∈ ppmProjection (A * H k) := by
  rfl

private noncomputable def ppmStepSeq {n K : ℕ}
    (step : Matrix (Fin n) (Fin K) ℝ → Matrix (Fin n) (Fin K) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (H₀ : Matrix (Fin n) (Fin K) ℝ) :
    ℕ → Matrix (Fin n) (Fin K) ℝ
  | 0 => H₀
  | 1 => step H₀
  | k + 2 => step (A * ppmStepSeq step A H₀ (k + 1))

/-- When `0 < K` and `K ∣ n`, every initialization `H₀` admits a valid Algorithm 1 trajectory. -/
theorem exists_isPpmTrajectory {n K : ℕ} (hK : 0 < K) (hdvd : K ∣ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (H₀ : Matrix (Fin n) (Fin K) ℝ) :
    ∃ H : ℕ → Matrix (Fin n) (Fin K) ℝ, IsPpmTrajectory A H₀ H := by
  classical
  let step : Matrix (Fin n) (Fin K) ℝ → Matrix (Fin n) (Fin K) ℝ :=
    fun C ↦ (ppmProjection_nonempty hK hdvd C).some
  refine ⟨ppmStepSeq step A H₀, rfl, ?_, fun k hk ↦ ?_⟩
  · exact (ppmProjection_nonempty hK hdvd H₀).some_mem
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
    exact (ppmProjection_nonempty hK hdvd (A * ppmStepSeq step A H₀ (m + 1))).some_mem

/-- Initialization error tolerance constant
`\theta = \frac{1}{4}\min\{1/\sqrt{K}, \gamma\sqrt{K}/(16(\alpha - \beta))\}`. -/
noncomputable def ppmTheta (K : ℕ) (α β γ : ℝ) : ℝ :=
  (1 / 4 : ℝ) * min (1 / Real.sqrt K) (γ * Real.sqrt K / (16 * (α - β)))

/-- Definitional unfolding of `ppmTheta`. -/
theorem ppmTheta_def (K : ℕ) (α β γ : ℝ) :
    ppmTheta K α β γ =
      (1 / 4 : ℝ) * min (1 / Real.sqrt K) (γ * Real.sqrt K / (16 * (α - β))) := by
  rfl

/-- Auxiliary threshold constant `\phi = c_1 \sqrt{K} / (16(\alpha - \beta))`. -/
noncomputable def ppmPhi (K : ℕ) (α β c₁ : ℝ) : ℝ :=
  c₁ * Real.sqrt K / (16 * (α - β))

/-- Definitional unfolding of `ppmPhi`. -/
theorem ppmPhi_def (K : ℕ) (α β c₁ : ℝ) :
    ppmPhi K α β c₁ = c₁ * Real.sqrt K / (16 * (α - β)) := by
  rfl

end ProjectionAndAlgorithm

/-! ### Symmetric Stochastic Block Model and Expectation Matrix -/

section SymmetricSBM

/-- Expected adjacency matrix `\mathbb{E}[A] = q 1_n 1_n^T + (p - q) H^* (H^*)^T` of a symmetric
SBM with parameters `(p, q)` and balanced clustering matrix `H*`. -/
def expectedSbmMatrix {n K : ℕ} (p q : ℝ) (Hstar : Matrix (Fin n) (Fin K) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  q • Matrix.of (fun _ _ ↦ (1 : ℝ)) + (p - q) • (Hstar * Hstarᵀ)

/-- Definitional unfolding of `expectedSbmMatrix`. -/
theorem expectedSbmMatrix_def {n K : ℕ} (p q : ℝ) (Hstar : Matrix (Fin n) (Fin K) ℝ) :
    expectedSbmMatrix p q Hstar =
      q • Matrix.of (fun _ _ ↦ (1 : ℝ)) + (p - q) • (Hstar * Hstarᵀ) := by
  rfl

/-- Entry formula for `expectedSbmMatrix`. -/
@[simp, grind =]
theorem expectedSbmMatrix_apply {n K : ℕ} (p q : ℝ) (Hstar : Matrix (Fin n) (Fin K) ℝ)
    (i j : Fin n) :
    expectedSbmMatrix p q Hstar i j = q + (p - q) * (Hstar * Hstarᵀ) i j := by
  simp [expectedSbmMatrix_def]

/-- `expectedSbmMatrix` is symmetric. -/
theorem isSymm_expectedSbmMatrix {n K : ℕ} (p q : ℝ) (Hstar : Matrix (Fin n) (Fin K) ℝ) :
    (expectedSbmMatrix p q Hstar).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, expectedSbmMatrix_apply]
  have hsym : (Hstar * Hstarᵀ) j i = (Hstar * Hstarᵀ) i j := by
    simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using
      congrFun (congrFun (Matrix.transpose_mul Hstar Hstarᵀ) j) i |>.symm
  rw [hsym]

/-- Entry of `expectedSbmMatrix` takes value `p` in the same community and `q` across
communities. -/
theorem expectedSbmMatrix_apply_eq_ite {n K : ℕ} (p q : ℝ)
    {Hstar : Matrix (Fin n) (Fin K) ℝ} (hH : Hstar ∈ balancedClusteringMatrices n K)
    (i j : Fin n) :
    expectedSbmMatrix p q Hstar i j = if (Hstar * Hstarᵀ) i j = 1 then p else q := by
  rw [expectedSbmMatrix_apply]
  rcases mul_transpose_eq_one_or_zero (balancedClusteringMatrices_subset hH) i j with h | h
  · simp [h]
  · simp [h]

/-- Symmetric Stochastic Block Model: `n ≥ 2`, `K ≥ 2`,
`p, q ∈ [0, 1]`, `H* ∈ \mathbb{H}_{n,K}`, and `A` is a symmetric random matrix with mutually
independent upper-triangular entries `{a_{ij}}_{1 ≤ i ≤ j ≤ n}` distributed as `Bern(p)` when
`h_i^{*T} h_j^* = 1` and `Bern(q)` when `h_i^{*T} h_j^* = 0`. -/
def IsSymmetricSBM {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ}
    (P : Measure Ω) (p q : ℝ) (Hstar : Matrix (Fin n) (Fin K) ℝ)
    (A : Ω → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  2 ≤ n ∧ 2 ≤ K ∧ p ∈ Set.Icc (0 : ℝ) 1 ∧ q ∈ Set.Icc (0 : ℝ) 1 ∧
    Hstar ∈ balancedClusteringMatrices n K ∧
    (∀ ω, (A ω).IsSymm) ∧
    (∀ i j, Measurable fun ω ↦ A ω i j) ∧
    iIndepFun (fun ij : {u : Fin n × Fin n // u.1 ≤ u.2} ↦ fun ω ↦ A ω ij.1.1 ij.1.2) P ∧
    (∀ i j, i ≤ j →
      ∀ (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1),
        HasLaw (fun ω ↦ A ω i j)
          (if (Hstar * Hstarᵀ) i j = 1 then Ber((1 : ℝ), 0, ⟨p, hp⟩)
            else Ber((1 : ℝ), 0, ⟨q, hq⟩)) P)

/-- Definitional unfolding of `IsSymmetricSBM`. -/
theorem isSymmetricSBM_def {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ}
    (P : Measure Ω) (p q : ℝ) (Hstar : Matrix (Fin n) (Fin K) ℝ)
    (A : Ω → Matrix (Fin n) (Fin n) ℝ) :
    IsSymmetricSBM P p q Hstar A ↔
      2 ≤ n ∧ 2 ≤ K ∧ p ∈ Set.Icc (0 : ℝ) 1 ∧ q ∈ Set.Icc (0 : ℝ) 1 ∧
        Hstar ∈ balancedClusteringMatrices n K ∧
        (∀ ω, (A ω).IsSymm) ∧
        (∀ i j, Measurable fun ω ↦ A ω i j) ∧
        iIndepFun (fun ij : {u : Fin n × Fin n // u.1 ≤ u.2} ↦ fun ω ↦ A ω ij.1.1 ij.1.2) P ∧
        (∀ i j, i ≤ j →
          ∀ (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1),
            HasLaw (fun ω ↦ A ω i j)
              (if (Hstar * Hstarᵀ) i j = 1 then Ber((1 : ℝ), 0, ⟨p, hp⟩)
                else Ber((1 : ℝ), 0, ⟨q, hq⟩)) P) := by
  rfl

/-- Characterization of `IsSymmetricSBM`. -/
@[simp, grind =]
theorem isSymmetricSBM_iff {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ}
    {P : Measure Ω} {p q : ℝ} {Hstar : Matrix (Fin n) (Fin K) ℝ}
    {A : Ω → Matrix (Fin n) (Fin n) ℝ} :
    IsSymmetricSBM P p q Hstar A ↔
      2 ≤ n ∧ 2 ≤ K ∧ p ∈ Set.Icc (0 : ℝ) 1 ∧ q ∈ Set.Icc (0 : ℝ) 1 ∧
        Hstar ∈ balancedClusteringMatrices n K ∧
        (∀ ω, (A ω).IsSymm) ∧
        (∀ i j, Measurable fun ω ↦ A ω i j) ∧
        iIndepFun (fun ij : {u : Fin n × Fin n // u.1 ≤ u.2} ↦ fun ω ↦ A ω ij.1.1 ij.1.2) P ∧
        (∀ i j, i ≤ j →
          ∀ (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1),
            HasLaw (fun ω ↦ A ω i j)
              (if (Hstar * Hstarᵀ) i j = 1 then Ber((1 : ℝ), 0, ⟨p, hp⟩)
                else Ber((1 : ℝ), 0, ⟨q, hq⟩)) P) := by
  rfl

namespace IsSymmetricSBM

/-- Vertex lower bound `2 ≤ n`. -/
theorem two_le_n {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ} {P : Measure Ω} {p q : ℝ}
    {Hstar : Matrix (Fin n) (Fin K) ℝ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSymmetricSBM P p q Hstar A) : 2 ≤ n :=
  (isSymmetricSBM_iff.mp h).1

/-- Community lower bound `2 ≤ K`. -/
theorem two_le_K {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ} {P : Measure Ω} {p q : ℝ}
    {Hstar : Matrix (Fin n) (Fin K) ℝ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSymmetricSBM P p q Hstar A) : 2 ≤ K :=
  (isSymmetricSBM_iff.mp h).2.1

/-- Within-community probability lies in `[0, 1]`. -/
theorem p_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ} {P : Measure Ω} {p q : ℝ}
    {Hstar : Matrix (Fin n) (Fin K) ℝ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSymmetricSBM P p q Hstar A) : p ∈ Set.Icc (0 : ℝ) 1 :=
  (isSymmetricSBM_iff.mp h).2.2.1

/-- Cross-community probability lies in `[0, 1]`. -/
theorem q_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ} {P : Measure Ω} {p q : ℝ}
    {Hstar : Matrix (Fin n) (Fin K) ℝ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSymmetricSBM P p q Hstar A) : q ∈ Set.Icc (0 : ℝ) 1 :=
  (isSymmetricSBM_iff.mp h).2.2.2.1

/-- Ground-truth partition matrix lies in `balancedClusteringMatrices n K`. -/
theorem Hstar_mem {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ} {P : Measure Ω} {p q : ℝ}
    {Hstar : Matrix (Fin n) (Fin K) ℝ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSymmetricSBM P p q Hstar A) : Hstar ∈ balancedClusteringMatrices n K :=
  (isSymmetricSBM_iff.mp h).2.2.2.2.1

/-- Symmetry of every realization `A ω`. -/
theorem isSymm {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ} {P : Measure Ω} {p q : ℝ}
    {Hstar : Matrix (Fin n) (Fin K) ℝ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSymmetricSBM P p q Hstar A) (ω : Ω) : (A ω).IsSymm :=
  (isSymmetricSBM_iff.mp h).2.2.2.2.2.1 ω

/-- Entrywise equality `A ω j i = A ω i j`. -/
theorem apply_symm {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ} {P : Measure Ω} {p q : ℝ}
    {Hstar : Matrix (Fin n) (Fin K) ℝ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSymmetricSBM P p q Hstar A) (ω : Ω) (i j : Fin n) : A ω j i = A ω i j :=
  congrFun (congrFun (h.isSymm ω) i) j

/-- Every entry `A · i j` is measurable. -/
theorem measurable_entry {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ} {P : Measure Ω} {p q : ℝ}
    {Hstar : Matrix (Fin n) (Fin K) ℝ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSymmetricSBM P p q Hstar A) (i j : Fin n) : Measurable fun ω ↦ A ω i j :=
  (isSymmetricSBM_iff.mp h).2.2.2.2.2.2.1 i j

/-- Upper-triangular entries are mutually independent. -/
theorem iIndepFun_upper {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ} {P : Measure Ω} {p q : ℝ}
    {Hstar : Matrix (Fin n) (Fin K) ℝ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSymmetricSBM P p q Hstar A) :
    iIndepFun (fun ij : {u : Fin n × Fin n // u.1 ≤ u.2} ↦ fun ω ↦ A ω ij.1.1 ij.1.2) P :=
  (isSymmetricSBM_iff.mp h).2.2.2.2.2.2.2.1

/-- Law of any entry `(i, j)` (using symmetry when `j < i`). -/
theorem hasLaw_entry {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ} {P : Measure Ω} {p q : ℝ}
    {Hstar : Matrix (Fin n) (Fin K) ℝ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSymmetricSBM P p q Hstar A) (i j : Fin n) :
    HasLaw (fun ω ↦ A ω i j)
      (if (Hstar * Hstarᵀ) i j = 1 then Ber((1 : ℝ), 0, ⟨p, h.p_mem_Icc⟩)
        else Ber((1 : ℝ), 0, ⟨q, h.q_mem_Icc⟩)) P := by
  have hspec := (isSymmetricSBM_iff.mp h).2.2.2.2.2.2.2.2
  rcases le_total i j with hij | hji
  · exact hspec i j hij h.p_mem_Icc h.q_mem_Icc
  · have hswap : (fun ω ↦ A ω i j) = fun ω ↦ A ω j i := funext fun ω ↦ (h.apply_symm ω i j).symm
    have hdot : (Hstar * Hstarᵀ) i j = (Hstar * Hstarᵀ) j i := by
      simpa [Matrix.transpose_mul, Matrix.transpose_transpose] using
        congrFun (congrFun (Matrix.transpose_mul Hstar Hstarᵀ) j) i
    rw [hswap, hdot]
    exact hspec j i hji h.p_mem_Icc h.q_mem_Icc

/-- Every entry `A ω i j` is `P`-almost surely `{0, 1}`-valued. -/
theorem ae_zero_or_one {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ} {P : Measure Ω} {p q : ℝ}
    {Hstar : Matrix (Fin n) (Fin K) ℝ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSymmetricSBM P p q Hstar A) (i j : Fin n) :
    ∀ᵐ ω ∂P, A ω i j = 0 ∨ A ω i j = 1 := by
  have hl := h.hasLaw_entry i j
  rw [ae_iff]
  have hs : MeasurableSet {x : ℝ | ¬ (x = 0 ∨ x = 1)} :=
    ((measurableSet_singleton (0 : ℝ)).union (measurableSet_singleton (1 : ℝ))).compl
  have hmeas : P {ω | ¬ (A ω i j = 0 ∨ A ω i j = 1)} =
      (if (Hstar * Hstarᵀ) i j = 1 then Ber((1 : ℝ), 0, ⟨p, h.p_mem_Icc⟩)
        else Ber((1 : ℝ), 0, ⟨q, h.q_mem_Icc⟩)) {x : ℝ | ¬ (x = 0 ∨ x = 1)} :=
    hl.measure_eq hs
  rw [hmeas]
  split_ifs <;>
    exact bernoulliMeasure_apply_of_notMem_of_notMem _ hs (by simp) (by simp)

/-- Every entry `A ω i j` lies in `[0, 1]` `P`-almost surely. -/
theorem ae_mem_Icc {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ} {P : Measure Ω} {p q : ℝ}
    {Hstar : Matrix (Fin n) (Fin K) ℝ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSymmetricSBM P p q Hstar A) (i j : Fin n) :
    ∀ᵐ ω ∂P, A ω i j ∈ Set.Icc (0 : ℝ) 1 :=
  (h.ae_zero_or_one i j).mono fun _ hω ↦ by
    rcases hω with h0 | h1
    · simp [h0]
    · simp [h1]

/-- Any measure `P` satisfying `IsSymmetricSBM` is a probability measure. -/
theorem isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ} {P : Measure Ω} {p q : ℝ}
    {Hstar : Matrix (Fin n) (Fin K) ℝ} {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (h : IsSymmetricSBM P p q Hstar A) : IsProbabilityMeasure P := by
  have hn : 0 < n := lt_of_lt_of_le (by decide) h.two_le_n
  let i₀ : Fin n := ⟨0, hn⟩
  have hl := h.hasLaw_entry i₀ i₀
  have : IsProbabilityMeasure
      (if (Hstar * Hstarᵀ) i₀ i₀ = 1 then Ber((1 : ℝ), 0, ⟨p, h.p_mem_Icc⟩)
        else Ber((1 : ℝ), 0, ⟨q, h.q_mem_Icc⟩)) := by
    split_ifs <;> infer_instance
  exact hl.isProbabilityMeasure

/-- Entrywise expectation `E[A_{ij}] = (expectedSbmMatrix p q H*)_{ij}`. -/
theorem integral_entry_eq_expectedSbmMatrix {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ}
    {P : Measure Ω} {p q : ℝ} {Hstar : Matrix (Fin n) (Fin K) ℝ}
    {A : Ω → Matrix (Fin n) (Fin n) ℝ} (h : IsSymmetricSBM P p q Hstar A) (i j : Fin n) :
    ∫ ω, A ω i j ∂P = expectedSbmMatrix p q Hstar i j := by
  have hl := h.hasLaw_entry i j
  rw [hl.integral_eq, expectedSbmMatrix_apply_eq_ite p q h.Hstar_mem i j]
  by_cases h1 : (Hstar * Hstarᵀ) i j = 1
  · simp only [h1, ite_true]
    rw [integral_bernoulliMeasure]
    simp
  · simp only [h1, ite_false]
    rw [integral_bernoulliMeasure]
    simp

end IsSymmetricSBM

/-- Canonical product-measure construction witnessing that `IsSymmetricSBM` is inhabited for all
valid parameters `n ≥ 2`, `K ≥ 2`, `p, q ∈ [0, 1]`, and `H* ∈ balancedClusteringMatrices n K`. -/
theorem exists_isSymmetricSBM {n K : ℕ} (hn : 2 ≤ n) (hK : 2 ≤ K) {p q : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    {Hstar : Matrix (Fin n) (Fin K) ℝ} (hH : Hstar ∈ balancedClusteringMatrices n K) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (A : Ω → Matrix (Fin n) (Fin n) ℝ),
      IsSymmetricSBM P p q Hstar A := by
  let U := {u : Fin n × Fin n // u.1 ≤ u.2}
  let μ : U → Measure ℝ := fun u ↦
    if (Hstar * Hstarᵀ) u.1.1 u.1.2 = 1 then Ber((1 : ℝ), 0, ⟨p, hp⟩)
    else Ber((1 : ℝ), 0, ⟨q, hq⟩)
  let P : Measure (∀ u : U, ℝ) := Measure.pi μ
  let A : (∀ u : U, ℝ) → Matrix (Fin n) (Fin n) ℝ := fun ω ↦
    Matrix.of fun i j ↦ if hij : i ≤ j then ω ⟨(i, j), hij⟩ else ω ⟨(j, i), (le_of_not_ge hij)⟩
  refine ⟨∀ u : U, ℝ, inferInstance, P, A, hn, hK, hp, hq, hH, ?_, ?_, ?_, ?_⟩
  · intro ω; ext i j
    simp only [Matrix.transpose_apply, A, Matrix.of_apply]
    by_cases hji : j ≤ i <;> by_cases hij : i ≤ j
    · simp only [hji, hij, dite_true]
      exact congrArg ω (Subtype.ext (Prod.ext (le_antisymm hji hij) (le_antisymm hij hji)))
    · simp only [hji, hij, dite_true, dite_false]
    · simp only [hji, hij, dite_true, dite_false]
    · exact absurd (le_total i j) (not_or.mpr ⟨hij, hji⟩)
  · intro i j
    by_cases hij : i ≤ j
    · have hf : (fun ω : ∀ u : U, ℝ ↦ A ω i j) = fun ω ↦ ω ⟨(i, j), hij⟩ := by
        ext ω; simp [A, hij]
      rw [hf]; exact measurable_pi_apply _
    · have hf : (fun ω : ∀ u : U, ℝ ↦ A ω i j) = fun ω ↦ ω ⟨(j, i), le_of_not_ge hij⟩ := by
        ext ω; simp [A, hij]
      rw [hf]; exact measurable_pi_apply _
  · have hind := iIndepFun_pi (μ := μ) (X := fun (_ : U) ↦ (id : ℝ → ℝ)) (fun _ ↦ aemeasurable_id)
    refine hind.congr fun u ↦ Filter.EventuallyEq.of_eq ?_
    ext ω
    simp [A, u.2]
  · intro i j hij _ _
    have hmp := measurePreserving_eval μ ⟨(i, j), hij⟩
    have hf : (fun ω : ∀ u : U, ℝ ↦ A ω i j) = fun ω ↦ ω ⟨(i, j), hij⟩ := by
      ext ω; simp [A, hij]
    rw [hf]
    simpa [μ] using hmp.hasLaw

end SymmetricSBM

end Papers.arxiv_2106_05644
