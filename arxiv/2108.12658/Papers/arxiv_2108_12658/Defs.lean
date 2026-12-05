module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Cole, Steve Kirkland, "Clusters in
   Markov chains via singular vectors of Laplacian matrices", arXiv:2108.12658 (arXiv:2108.12658v1),
   https://arxiv.org/abs/2108.12658, DOI: https://doi.org/10.1016/j.laa.2022.11.015. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.OperatorNormSchur
public import PaperLib.Combinatorics.Digraph.WeightedLaplacian
public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import TauCeti.Analysis.InnerProductSpace.SingularValues

/-!
# Definitions, Clustering Algorithm, and Benchmark Objects for Markov Chain Clustering

Formalizes the foundational definitions, algorithmic specifications, and concrete benchmark
constructions from Sam Cole and Steve Kirkland, *"Clusters in Markov chains via singular
vectors of Laplacian matrices"* (`arXiv:2108.12658v1`):

1. **Markov Laplacian and Dangling Node Fix (`defn:dnf`)**: `laplacian` (`L(A) = diag(r) - A`,
   reducing to `1 - T` on row-stochastic matrices) and `dnf`
   (`dnf(T) = T + n⁻¹ • (J - T * J)`), together with row-stochasticity preservation on
   row-substochastic matrices.
2. **Completely and Nearly Decoupled Markov Chains (`defn:purelyclustered`, `def:nrlyde`,
   `rmk:inessential`)**: `IsCompletelyDecoupled`, `IsIrreduciblyCompletelyDecoupled`,
   `IsNearlyDecoupled`, block-diagonal equivalence, and the `3 × 3` inessential-state counterexample
   `inessentialExampleMatrix`.
3. **Coupling Matrix and Diagonal Dominance (`W_u(A)`)**: `couplingEntry`, `couplingMatrix`,
   row-stochasticity preservation, identity on completely decoupled chains, and the `1 - ε`
   diagonal lower bound under `‖T - S‖_∞ ≤ ε`.
4. **Left Singular Vector Algorithm and Left-Iterative Weight Vector (`alg`, `defn:liwv`,
   `alg+liwv`)**: recursive subcluster refinement `IsLSVLIWVRefine` and top-level run
   `IsLSVLIWVRun`, cluster nonemptiness and disjointness, nonnegativity and cluster-support
   positivity of `v(T, τ)`, a concrete `2 × 2` multi-cluster run witness, and the `8 × 8` Courtois
   benchmark matrix `courtoisMatrix`.
5. **Bipartite Random Walk Matrix and Assignment Clustering Error (`sec:twomode`, `eq:err`,
   `fig:Kll`)**: `bipartiteWalkMatrix`, `symmDiffCard`, and `clusterError`.

## Main declarations

- `laplacian`, `dnf`, `dnf_mem_rowStochastic`, `dnf_eq_self_of_mem_rowStochastic`
- `IsCompletelyDecoupled`, `IsIrreduciblyCompletelyDecoupled`, `IsNearlyDecoupled`
- `inessentialExampleMatrix`, `inessentialExampleMatrix_mem_rowStochastic`,
  `not_isCompletelyDecoupled_inessentialExampleMatrix`
- `couplingEntry`, `couplingMatrix`, `couplingMatrix_mem_rowStochastic`,
  `le_couplingEntry_diag_of_maxRowL1Norm_le`
- `IsLSVLIWVRefine`, `IsLSVLIWVRun`, `IsLSVLIWVRun.nonempty_of_mem`,
  `IsLSVLIWVRun.disjoint_clusters`, `IsLSVLIWVRun.pos_weight_of_mem_cluster`,
  `isLSVLIWVRun_witness_fin_two`
- `courtoisMatrix`, `courtoisMatrix_mem_rowStochastic`, `courtoisMatrix_isIrreducible`
- `bipartiteWalkMatrix`, `bipartiteWalkMatrix_mem_rowStochastic`, `symmDiffCard`, `clusterError`,
  `clusterError_eq_zero_iff_perm`

## Source correspondence

- `paper.tex` (`arXiv:2108.12658v1`):
  - Section 1.2 (L171–188): `laplacian`, `dnf`.
  - Section 2.1 (L201–242): `IsCompletelyDecoupled`,
    `IsNearlyDecoupled`, `inessentialExampleMatrix`, `couplingEntry`, `couplingMatrix`,
    `le_couplingEntry_diag_of_maxRowL1Norm_le`.
  - Section 2.2 & Appendix B (L261–408, L1467–1490): `IsLSVLIWVRefine`, `IsLSVLIWVRun`,
    `isLSVLIWVRun_witness_fin_two`,
    `courtoisMatrix`.
  - Section 3.2 (L917) & Section 3.5 (L1260–1278): `bipartiteWalkMatrix`, `symmDiffCard`,
    `clusterError`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for discrepancies in Sections 2.3–2.5
and Appendix A.
-/

public section

namespace Papers.arxiv_2108_12658

open scoped Matrix InnerProductSpace

/-! ### 1. Laplacian and Dangling Node Fix -/

section LaplacianAndDNF

/-- The Markov Laplacian `L(A) = diag(r₁, …, rₙ) - A`, where `rᵢ = ∑ j, A i j` is the `i`-th row
sum of `A`. -/
@[expose] noncomputable def laplacian {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup R] (A : Matrix ι ι R) : Matrix ι ι R :=
  A.outLaplacian

/-- Definitional unfolding of `laplacian`. -/
theorem laplacian_def {ι R : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup R]
    (A : Matrix ι ι R) : laplacian A = A.outLaplacian := rfl

@[simp, grind =]
theorem laplacian_apply {ι R : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup R]
    (A : Matrix ι ι R) (i j : ι) :
    laplacian A i j = (if i = j then ∑ k, A i k else 0) - A i j := by
  simp [laplacian, Matrix.outLaplacian_apply, Matrix.outWeight_def]

/-- For a row-stochastic matrix `T`, `laplacian T = 1 - T`. -/
theorem laplacian_eq_one_sub_of_mem_rowStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hT : T ∈ Matrix.rowStochastic ℝ ι) :
    laplacian T = 1 - T := by
  ext i j
  simp [laplacian_apply, Matrix.one_apply, Matrix.sum_row_of_mem_rowStochastic hT i]

/-- Every row of `laplacian A` sums to zero (`laplacian A *ᵥ 1 = 0`). -/
theorem laplacian_mulVec_one {ι R : Type*} [Fintype ι] [DecidableEq ι] [NonAssocRing R]
    (A : Matrix ι ι R) : laplacian A *ᵥ 1 = 0 := by
  ext i
  simp [Matrix.mulVec, dotProduct, laplacian_apply, Finset.sum_sub_distrib]

/-- The **dangling node fix** `dnf(T) = T + n⁻¹ • (J - T * J)` of an `n × n` real matrix `T`,
distributing `1 - ∑ k, T i k` uniformly across row `i`. -/
@[expose] noncomputable def dnf {ι : Type*} [Fintype ι] (T : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  T + (Fintype.card ι : ℝ)⁻¹ •
    (Matrix.of (fun _ _ : ι ↦ (1 : ℝ)) - T * Matrix.of (fun _ _ : ι ↦ (1 : ℝ)))

/-- Definitional unfolding of `dnf`. -/
theorem dnf_def {ι : Type*} [Fintype ι] (T : Matrix ι ι ℝ) :
    dnf T = T + (Fintype.card ι : ℝ)⁻¹ •
      (Matrix.of (fun _ _ : ι ↦ (1 : ℝ)) - T * Matrix.of (fun _ _ : ι ↦ (1 : ℝ))) := rfl

@[simp, grind =]
theorem dnf_apply {ι : Type*} [Fintype ι] (T : Matrix ι ι ℝ) (i j : ι) :
    dnf T i j = T i j + (Fintype.card ι : ℝ)⁻¹ * (1 - ∑ k : ι, T i k) := by
  simp [dnf, Matrix.mul_apply]

/-- Algebraic identity `dnf T = T + (1 - T) * completeConsensus ι`. -/
theorem dnf_eq_add_mul_completeConsensus {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℝ) :
    dnf T = T + (1 - T) * Matrix.completeConsensus ι := by
  ext i j
  simp only [dnf_apply, Matrix.add_apply, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply,
    Matrix.mul_apply, Matrix.completeConsensus_apply, ← Finset.sum_mul]
  ring

/-- Difference identity `dnf T - T = (1 - T) * completeConsensus ι`. -/
theorem dnf_sub_self_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℝ) :
    dnf T - T = (1 - T) * Matrix.completeConsensus ι := by
  rw [dnf_eq_add_mul_completeConsensus, add_sub_cancel_left]

/-- Difference identity `T - dnf T = (T - 1) * completeConsensus ι`. -/
theorem self_sub_dnf_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℝ) :
    T - dnf T = (T - 1) * Matrix.completeConsensus ι := by
  calc
    T - dnf T = -(dnf T - T) := (neg_sub _ _).symm
    _ = -((1 - T) * Matrix.completeConsensus ι) := by rw [dnf_sub_self_eq]
    _ = (-(1 - T)) * Matrix.completeConsensus ι := (neg_mul _ _).symm
    _ = (T - 1) * Matrix.completeConsensus ι := by rw [neg_sub]

/-- The dangling node fix of any row-substochastic matrix is row-stochastic. -/
theorem dnf_mem_rowStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hT : T.IsRowSubstochastic) :
    dnf T ∈ Matrix.rowStochastic ℝ ι := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [dnf_apply]
    have h0 : 0 ≤ T i j := hT.nonneg i j
    have h1 : 0 ≤ 1 - ∑ k, T i k := sub_nonneg.mpr (hT.rowSum_le_one i)
    exact add_nonneg h0 (mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) h1)
  · cases isEmpty_or_nonempty ι with
    | inl _ => exact isEmptyElim i
    | inr _ =>
      have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      simp only [dnf_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul]
      field_simp [hne]
      ring

/-- On a matrix that is already row-stochastic, `dnf T = T`. -/
theorem dnf_eq_self_of_mem_rowStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hT : T ∈ Matrix.rowStochastic ℝ ι) :
    dnf T = T := by
  ext i j
  simp [dnf_apply, Matrix.sum_row_of_mem_rowStochastic hT i]

end LaplacianAndDNF

/-! ### 2. Completely Decoupled and Nearly Decoupled Markov Chains -/

section Decoupled

/-- A transition matrix `T` is **completely decoupled** if its state space partitions into `k ≥ 2`
nonempty blocks `π : ι → Fin k` with zero inter-block transitions and row-stochastic diagonal
blocks (equivalently, `T` is permutation-similar to a direct sum of `k ≥ 2` nonempty stochastic
matrices). -/
@[expose] def IsCompletelyDecoupled {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℝ) : Prop :=
  ∃ (k : ℕ) (π : ι → Fin k),
    2 ≤ k ∧
    Function.Surjective π ∧
    (∀ i j, π i ≠ π j → T i j = 0) ∧
    ∀ c : Fin k,
      T.submatrix (fun x : {i : ι // π i = c} ↦ x.1) (fun x : {i : ι // π i = c} ↦ x.1) ∈
        Matrix.rowStochastic ℝ {i : ι // π i = c}

/-- Definitional unfolding of `IsCompletelyDecoupled`. -/
theorem isCompletelyDecoupled_def {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℝ) :
    IsCompletelyDecoupled T ↔
      ∃ (k : ℕ) (π : ι → Fin k),
        2 ≤ k ∧
        Function.Surjective π ∧
        (∀ i j, π i ≠ π j → T i j = 0) ∧
        ∀ c : Fin k,
          T.submatrix (fun x : {i : ι // π i = c} ↦ x.1) (fun x : {i : ι // π i = c} ↦ x.1) ∈
            Matrix.rowStochastic ℝ {i : ι // π i = c} := Iff.rfl

@[grind =]
theorem isCompletelyDecoupled_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (T : Matrix ι ι ℝ) :
    IsCompletelyDecoupled T ↔
      ∃ (k : ℕ) (π : ι → Fin k),
        2 ≤ k ∧
        Function.Surjective π ∧
        (∀ i j, π i ≠ π j → T i j = 0) ∧
        ∀ c : Fin k,
          T.submatrix (fun x : {i : ι // π i = c} ↦ x.1) (fun x : {i : ι // π i = c} ↦ x.1) ∈
            Matrix.rowStochastic ℝ {i : ι // π i = c} := Iff.rfl

/-- Every completely decoupled matrix is row-stochastic. -/
theorem IsCompletelyDecoupled.mem_rowStochastic {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hT : IsCompletelyDecoupled T) :
    T ∈ Matrix.rowStochastic ℝ ι := by
  classical
  obtain ⟨k, π, _, _, hoff, hdiag⟩ := hT
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · by_cases hij : π i = π j
    · have h := Matrix.nonneg_of_mem_rowStochastic (hdiag (π i))
        (i := ⟨i, rfl⟩) (j := ⟨j, hij.symm⟩)
      simpa using h
    · rw [hoff i j hij]
  · have hsum : ∑ j : ι, T i j = ∑ j ∈ Finset.univ.filter (fun j ↦ π j = π i), T i j := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hij
      · rfl
      · exact hoff i j (Ne.symm hij)
    have hsub :
        (∑ j ∈ Finset.univ.filter (fun j ↦ π j = π i), T i j) =
          ∑ x : {j : ι // π j = π i},
            (T.submatrix (fun y : {j : ι // π j = π i} ↦ y.1)
              (fun y : {j : ι // π j = π i} ↦ y.1)) ⟨i, rfl⟩ x := by
      refine Finset.sum_subtype _
        (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))) _
    rw [hsum, hsub]
    exact Matrix.sum_row_of_mem_rowStochastic (hdiag (π i)) ⟨i, rfl⟩

/-- Any completely decoupled transition matrix acts on at least `2` states. -/
theorem IsCompletelyDecoupled.two_le_card {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} (hT : IsCompletelyDecoupled T) :
    2 ≤ Fintype.card ι := by
  obtain ⟨k, π, hk, hsurj, _, _⟩ := hT
  calc
    2 ≤ k := hk
    _ = Fintype.card (Fin k) := (Fintype.card_fin k).symm
    _ ≤ Fintype.card ι := Fintype.card_le_of_surjective π hsurj

/-- A direct sum `Matrix.blockDiagonal' B` of `k ≥ 2` nonempty row-stochastic blocks is completely
decoupled. -/
theorem isCompletelyDecoupled_of_blockDiagonal' {k : ℕ} {β : Fin k → Type*}
    [∀ c, Fintype (β c)] [∀ c, DecidableEq (β c)] [∀ c, Nonempty (β c)]
    (hk : 2 ≤ k) (B : ∀ c : Fin k, Matrix (β c) (β c) ℝ)
    (hB : ∀ c : Fin k, B c ∈ Matrix.rowStochastic ℝ (β c)) :
    IsCompletelyDecoupled (Matrix.blockDiagonal' B) := by
  refine ⟨k, Sigma.fst, hk, fun c ↦ let ⟨x⟩ := ‹∀ c, Nonempty (β c)› c; ⟨⟨c, x⟩, rfl⟩,
    fun ⟨c₁, x₁⟩ ⟨c₂, x₂⟩ hne ↦ by simp [Matrix.blockDiagonal'_apply, hne], fun c ↦ ?_⟩
  let e : {u : Σ a : Fin k, β a // u.1 = c} ≃ β c :=
    { toFun := fun u ↦ u.2 ▸ u.1.2
      invFun := fun x ↦ ⟨⟨c, x⟩, rfl⟩
      left_inv := fun ⟨⟨c', x'⟩, hc'⟩ ↦ by subst hc'; rfl
      right_inv := fun _ ↦ rfl }
  have hsub :
      (Matrix.blockDiagonal' B).submatrix (fun u : {u : Σ a : Fin k, β a // u.1 = c} ↦ u.1)
        (fun u : {u : Σ a : Fin k, β a // u.1 = c} ↦ u.1) =
      (B c).reindex e.symm e.symm := by
    ext ⟨⟨c₁, x₁⟩, hc₁⟩ ⟨⟨c₂, x₂⟩, hc₂⟩
    dsimp only at hc₁ hc₂
    subst hc₁ hc₂
    simp [Matrix.submatrix_apply, Matrix.reindex_apply, Matrix.blockDiagonal'_apply, e]
  rw [hsub]
  exact Matrix.reindex_mem_rowStochastic (hB c)

/-- A transition matrix `T` is **irreducibly completely decoupled** if it is completely decoupled
into `k ≥ 2` nonempty blocks each of which is an irreducible row-stochastic matrix. -/
@[expose] def IsIrreduciblyCompletelyDecoupled {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℝ) : Prop :=
  ∃ (k : ℕ) (π : ι → Fin k),
    2 ≤ k ∧
    Function.Surjective π ∧
    (∀ i j, π i ≠ π j → T i j = 0) ∧
    ∀ c : Fin k,
      let B := T.submatrix (fun x : {i : ι // π i = c} ↦ x.1) (fun x : {i : ι // π i = c} ↦ x.1)
      B ∈ Matrix.rowStochastic ℝ {i : ι // π i = c} ∧ B.IsIrreducible

/-- Definitional unfolding of `IsIrreduciblyCompletelyDecoupled`. -/
theorem isIrreduciblyCompletelyDecoupled_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℝ) :
    IsIrreduciblyCompletelyDecoupled T ↔
      ∃ (k : ℕ) (π : ι → Fin k),
        2 ≤ k ∧
        Function.Surjective π ∧
        (∀ i j, π i ≠ π j → T i j = 0) ∧
        ∀ c : Fin k,
          let B :=
            T.submatrix (fun x : {i : ι // π i = c} ↦ x.1) (fun x : {i : ι // π i = c} ↦ x.1)
          B ∈ Matrix.rowStochastic ℝ {i : ι // π i = c} ∧ B.IsIrreducible := Iff.rfl

/-- Every irreducibly completely decoupled matrix is completely decoupled. -/
theorem IsIrreduciblyCompletelyDecoupled.isCompletelyDecoupled {ι : Type*} [Fintype ι]
    [DecidableEq ι] {T : Matrix ι ι ℝ} (hT : IsIrreduciblyCompletelyDecoupled T) :
    IsCompletelyDecoupled T := by
  obtain ⟨k, π, hk, hsurj, hoff, hblock⟩ := hT
  exact ⟨k, π, hk, hsurj, hoff, fun c ↦ (hblock c).1⟩

/-- Given `ε > 0` and a matrix norm function `normFn`, a row-stochastic matrix `T` is
**`(ε, normFn)`-nearly decoupled** if there exists a completely decoupled stochastic matrix `S`
with `normFn (S - T) ≤ ε`. -/
@[expose] def IsNearlyDecoupled {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ℝ) (normFn : Matrix ι ι ℝ → ℝ) (T : Matrix ι ι ℝ) : Prop :=
  0 < ε ∧ T ∈ Matrix.rowStochastic ℝ ι ∧
    ∃ S : Matrix ι ι ℝ, IsCompletelyDecoupled S ∧ normFn (S - T) ≤ ε

/-- Definitional unfolding of `IsNearlyDecoupled`. -/
theorem isNearlyDecoupled_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ℝ) (normFn : Matrix ι ι ℝ → ℝ) (T : Matrix ι ι ℝ) :
    IsNearlyDecoupled ε normFn T ↔
      0 < ε ∧ T ∈ Matrix.rowStochastic ℝ ι ∧
        ∃ S : Matrix ι ι ℝ, IsCompletelyDecoupled S ∧ normFn (S - T) ≤ ε := Iff.rfl

@[grind =]
theorem isNearlyDecoupled_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ε : ℝ) (normFn : Matrix ι ι ℝ → ℝ) (T : Matrix ι ι ℝ) :
    IsNearlyDecoupled ε normFn T ↔
      0 < ε ∧ T ∈ Matrix.rowStochastic ℝ ι ∧
        ∃ S : Matrix ι ι ℝ, IsCompletelyDecoupled S ∧ normFn (S - T) ≤ ε := Iff.rfl

end Decoupled

/-! ### 3. Inessential-State Counterexample (`rmk:inessential`) -/

section InessentialRemark

/-- The `3 × 3` transition matrix with two absorbing states `{0, 1}` and one inessential state `2`
transitioning with probability `1/2` to each absorbing state. -/
noncomputable def inessentialExampleMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j : Fin 3 ↦
    if i = 0 then (if j = 0 then 1 else 0)
    else if i = 1 then (if j = 1 then 1 else 0)
    else (if j = 2 then 0 else 1 / 2)

/-- `inessentialExampleMatrix` is row-stochastic. -/
theorem inessentialExampleMatrix_mem_rowStochastic :
    inessentialExampleMatrix ∈ Matrix.rowStochastic ℝ (Fin 3) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> dsimp [inessentialExampleMatrix] <;> norm_num
  · fin_cases i
    · simp [inessentialExampleMatrix]
    · simp [inessentialExampleMatrix]
    · simp [inessentialExampleMatrix, Fin.sum_univ_three]
      norm_num

/-- `inessentialExampleMatrix` has eigenvalue `1` with geometric multiplicity at least `2`
(witnessed by the two linearly independent invariant vectors `(1, 0, 1/2)ᵀ` and `(0, 1, 1/2)ᵀ`). -/
theorem inessentialExampleMatrix_one_eigenspace_two_le :
    ∃ v₁ v₂ : Fin 3 → ℝ,
      LinearIndependent ℝ ![v₁, v₂] ∧
      inessentialExampleMatrix *ᵥ v₁ = v₁ ∧
      inessentialExampleMatrix *ᵥ v₂ = v₂ := by
  let v₁ : Fin 3 → ℝ := ![1, 0, 1 / 2]
  let v₂ : Fin 3 → ℝ := ![0, 1, 1 / 2]
  refine ⟨v₁, v₂, ?_, ?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg
    have h0 := congrFun hg 0
    have h1 := congrFun hg 1
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, smul_eq_mul, v₁, v₂, Pi.zero_apply] at h0 h1
    intro i
    fin_cases i <;> simp <;> linarith
  · ext i
    fin_cases i <;> simp [inessentialExampleMatrix, v₁, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
  · ext i
    fin_cases i <;> simp [inessentialExampleMatrix, v₂, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]

/-- `inessentialExampleMatrix` is **not** completely decoupled: state `2` has positive transitions
to both absorbing states `0` and `1`, so no partition into `k ≥ 2` nonempty blocks has zero
inter-block transitions. -/
theorem not_isCompletelyDecoupled_inessentialExampleMatrix :
    ¬ IsCompletelyDecoupled inessentialExampleMatrix := by
  rintro ⟨k, π, hk, hsurj, hoff, _⟩
  have h20 : π 2 = π 0 := by
    by_contra hne
    have hval := hoff 2 0 hne
    simp [inessentialExampleMatrix] at hval
  have h21 : π 2 = π 1 := by
    by_contra hne
    have hval := hoff 2 1 hne
    simp [inessentialExampleMatrix] at hval
  have h01 : π 0 = π 1 := h20.symm.trans h21
  have hcard1 : Fintype.card (Fin k) ≤ 1 := by
    rw [Fintype.card_le_one_iff_subsingleton]
    refine ⟨fun a b ↦ ?_⟩
    obtain ⟨ia, rfl⟩ := hsurj a
    obtain ⟨ib, rfl⟩ := hsurj b
    fin_cases ia <;> fin_cases ib <;> simp [h01, h20]
  rw [Fintype.card_fin] at hcard1
  omega

end InessentialRemark

/-! ### 4. Coupling Matrix -/

section CouplingMatrix

/-- The `(i, j)` entry `(uᵢᵀ A_{ij} 1) / (uᵢᵀ 1)` of the coupling matrix of `A` with respect to
the partition `π : ι → κ` and weight vector `u : ι → ℝ`. -/
@[expose] noncomputable def couplingEntry {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (π : ι → κ) (u : ι → ℝ) (A : Matrix ι ι ℝ) (i j : κ) : ℝ :=
  (∑ r ∈ Finset.univ.filter (fun r ↦ π r = i),
    ∑ s ∈ Finset.univ.filter (fun s ↦ π s = j), u r * A r s) /
    (∑ r ∈ Finset.univ.filter (fun r ↦ π r = i), u r)

/-- Definitional unfolding of `couplingEntry`. -/
theorem couplingEntry_def {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (π : ι → κ) (u : ι → ℝ) (A : Matrix ι ι ℝ) (i j : κ) :
    couplingEntry π u A i j =
      (∑ r ∈ Finset.univ.filter (fun r ↦ π r = i),
        ∑ s ∈ Finset.univ.filter (fun s ↦ π s = j), u r * A r s) /
        (∑ r ∈ Finset.univ.filter (fun r ↦ π r = i), u r) := rfl

@[simp, grind =]
theorem couplingEntry_apply {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (π : ι → κ) (u : ι → ℝ) (A : Matrix ι ι ℝ) (i j : κ) :
    couplingEntry π u A i j =
      (∑ r ∈ Finset.univ.filter (fun r ↦ π r = i),
        ∑ s ∈ Finset.univ.filter (fun s ↦ π s = j), u r * A r s) /
        (∑ r ∈ Finset.univ.filter (fun r ↦ π r = i), u r) := rfl

/-- The **coupling matrix** `W_u(A)` of `A` with respect to a partition `π : ι → κ` and a weight
vector `u : ι → ℝ`. -/
@[expose] noncomputable def couplingMatrix {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (π : ι → κ) (u : ι → ℝ) (A : Matrix ι ι ℝ) : Matrix κ κ ℝ :=
  Matrix.of fun i j ↦ couplingEntry π u A i j

/-- Definitional unfolding of `couplingMatrix`. -/
theorem couplingMatrix_def {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (π : ι → κ) (u : ι → ℝ) (A : Matrix ι ι ℝ) :
    couplingMatrix π u A = Matrix.of fun i j ↦ couplingEntry π u A i j := rfl

@[simp, grind =]
theorem couplingMatrix_apply {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    (π : ι → κ) (u : ι → ℝ) (A : Matrix ι ι ℝ) (i j : κ) :
    couplingMatrix π u A i j = couplingEntry π u A i j := rfl

private lemma sum_filter_weight_pos {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {π : ι → κ} (hπ : Function.Surjective π) {u : ι → ℝ} (hu : ∀ r, 0 < u r) (i : κ) :
    0 < ∑ r ∈ Finset.univ.filter (fun r ↦ π r = i), u r := by
  obtain ⟨r₀, hr₀⟩ := hπ i
  refine Finset.sum_pos (fun r _ ↦ hu r) ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀⟩⟩

/-- For any row-stochastic matrix `T`, surjective partition `π : ι → κ`, and strictly positive
weight vector `u`, the coupling matrix `couplingMatrix π u T` is row-stochastic. -/
theorem couplingMatrix_mem_rowStochastic {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ]
    {π : ι → κ} (hπ : Function.Surjective π) {u : ι → ℝ} (hu : ∀ r, 0 < u r)
    {T : Matrix ι ι ℝ} (hT : T ∈ Matrix.rowStochastic ℝ ι) :
    couplingMatrix π u T ∈ Matrix.rowStochastic ℝ κ := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · rw [couplingMatrix_apply, couplingEntry_apply]
    refine div_nonneg ?_ (sum_filter_weight_pos hπ hu i).le
    refine Finset.sum_nonneg fun r _ ↦ Finset.sum_nonneg fun s _ ↦ ?_
    exact mul_nonneg (hu r).le (Matrix.nonneg_of_mem_rowStochastic hT)
  · have hden : ∑ r ∈ Finset.univ.filter (fun r ↦ π r = i), u r ≠ 0 :=
      (sum_filter_weight_pos hπ hu i).ne'
    simp only [couplingMatrix_apply, couplingEntry_apply, ← Finset.sum_div]
    rw [div_eq_one_iff_eq hden, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp_rw [← Finset.mul_sum]
    have hpart :
        (∑ j : κ, ∑ s ∈ Finset.univ.filter (fun s ↦ π s = j), T r s) = ∑ s : ι, T r s :=
      Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset κ))
        (fun s _ ↦ Finset.mem_univ (π s)) _
    rw [hpart, Matrix.sum_row_of_mem_rowStochastic hT r, mul_one]

/-- Remark (L241): if `T` is within `ε` in `‖·‖_∞` (`Matrix.maxRowL1Norm`) of a block-diagonal
row-stochastic matrix `S` adapted to `π`, then every diagonal entry of `couplingMatrix π u T` is
at least `1 - ε` for any strictly positive weight vector `u`. -/
theorem le_couplingEntry_diag_of_maxRowL1Norm_le {ι κ : Type*} [Fintype ι] [DecidableEq κ]
    {π : ι → κ} {S T : Matrix ι ι ℝ}
    (hS_row : ∀ r, ∑ s, S r s = 1)
    (hS_off : ∀ r s, π r ≠ π s → S r s = 0)
    {ε : ℝ} (hET : Matrix.maxRowL1Norm (T - S) ≤ ε)
    {u : ι → ℝ} (hu : ∀ r, 0 < u r) {c : κ} (hc : ∃ r, π r = c) :
    1 - ε ≤ couplingEntry π u T c c := by
  let Fc := Finset.univ.filter (fun r : ι ↦ π r = c)
  have hFc : Fc.Nonempty := by
    obtain ⟨r₀, hr₀⟩ := hc
    exact ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr₀⟩⟩
  have hden_pos : 0 < ∑ r ∈ Fc, u r := Finset.sum_pos (fun r _ ↦ hu r) hFc
  have hrow_lb : ∀ r ∈ Fc, 1 - ε ≤ ∑ s ∈ Fc, T r s := by
    intro r hr
    have hrc : π r = c := (Finset.mem_filter.mp hr).2
    have hS_block : ∑ s ∈ Fc, S r s = 1 := by
      have h1 : ∑ s ∈ Fc, S r s = ∑ s : ι, S r s := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        split_ifs with hs
        · rfl
        · exact (hS_off r s (by rw [hrc]; exact Ne.symm hs)).symm
      rw [h1, hS_row r]
    have hdiff_sum : |∑ s ∈ Fc, (T r s - S r s)| ≤ ε := by
      calc
        |∑ s ∈ Fc, (T r s - S r s)|
            ≤ ∑ s ∈ Fc, |T r s - S r s| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s : ι, ‖(T - S) r s‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
              abs_nonneg _
        _ = Matrix.rowL1Norm (T - S) r := rfl
        _ ≤ Matrix.maxRowL1Norm (T - S) := Matrix.rowL1Norm_le_maxRowL1Norm _ r
        _ ≤ ε := hET
    have hneg : -ε ≤ ∑ s ∈ Fc, (T r s - S r s) := (abs_le.mp hdiff_sum).1
    rw [Finset.sum_sub_distrib, hS_block] at hneg
    linarith
  rw [couplingEntry_apply, le_div_iff₀ hden_pos]
  calc
    (1 - ε) * ∑ r ∈ Fc, u r = ∑ r ∈ Fc, u r * (1 - ε) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ r ∈ Fc, u r * ∑ s ∈ Fc, T r s :=
      Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_left (hrow_lb r hr) (hu r).le
    _ = ∑ r ∈ Fc, ∑ s ∈ Fc, u r * T r s :=
      Finset.sum_congr rfl fun r _ ↦ Finset.mul_sum _ _ _

end CouplingMatrix

/-! ### 5. Left Singular Vector Algorithm (`alg`, `defn:liwv`, `alg+liwv`) and Courtois Matrix -/

section AlgorithmAndLIWV

/-- The second smallest singular value `σ_{n - 2}(I - M)` of the Laplacian of the dangling-node-fix
principal submatrix `M = dnf(T[S])` on a finite index set `S` (defaulting to `0` when
`S.card ≤ 1`). -/
@[expose] noncomputable def secondSmallestLaplacianSV {ι : Type*} [DecidableEq ι]
    (T : Matrix ι ι ℝ) (S : Finset ι) : ℝ :=
  let M : Matrix S S ℝ :=
    dnf (T.submatrix (fun x : S ↦ x.1) (fun x : S ↦ x.1))
  ((1 - M).toEuclideanLin).singularValues (S.card - 2)

/-- Operational specification of recursive subcluster refinement in the Left Singular Vector
clustering algorithm with Left-Iterative Weight Vector updates on a candidate subcluster
`S : Finset ι`.

Starting from weight vector `w_in : ι → ℝ`, if `S.card ≤ 1` or `secondSmallestLaplacianSV T S > τ`
no further split is performed, returning the leaf cluster `{S}` with `w_in` unchanged; otherwise,
given a unit left singular vector `u` corresponding to `σ = secondSmallestLaplacianSV T S ≤ τ` with
at least one strictly positive and one strictly negative entry, it replaces `w_in` on `S` by `|u|`,
splits `S` into `S₁ = {i ∈ S | 0 < u i}` and `S₂ = {i ∈ S | u i < 0}`, recurses sequentially on
`S₁` (updating `w_mid`) and then `S₂` (updating `w_out`), and returns `P₁ ∪ P₂` (leaving any zero
entries of `u` in `S` outside `P₁ ∪ P₂`). -/
inductive IsLSVLIWVRefine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℝ) (τ : ℝ) :
    Finset ι → (ι → ℝ) → Finset (Finset ι) → (ι → ℝ) → Prop
  | stop (S : Finset ι) (w : ι → ℝ)
      (hstop : S.card ≤ 1 ∨ τ < secondSmallestLaplacianSV T S) :
      IsLSVLIWVRefine T τ S w {S} w
  | split (S : Finset ι) (w_in w_mid w_out : ι → ℝ)
      (u : S → ℝ) (P₁ P₂ : Finset (Finset ι))
      (hcard : 2 ≤ S.card)
      (hσ : secondSmallestLaplacianSV T S ≤ τ)
      (hu_norm : ∑ x : S, u x ^ 2 = 1)
      (hu_sv :
        let M : Matrix S S ℝ :=
          dnf (T.submatrix (fun x : S ↦ x.1) (fun x : S ↦ x.1))
        ((1 - M) * (1 - M)ᵀ) *ᵥ u = (secondSmallestLaplacianSV T S ^ 2) • u)
      (hu_pos : ∃ x : S, 0 < u x)
      (hu_neg : ∃ x : S, u x < 0)
      (hrun₁ :
        let S₁ : Finset ι :=
          (S.attach.filter fun x ↦ 0 < u x).map ⟨Subtype.val, Subtype.val_injective⟩
        let w₁ : ι → ℝ := fun i ↦ if hi : i ∈ S then |u ⟨i, hi⟩| else w_in i
        IsLSVLIWVRefine T τ S₁ w₁ P₁ w_mid)
      (hrun₂ :
        let S₂ : Finset ι :=
          (S.attach.filter fun x ↦ u x < 0).map ⟨Subtype.val, Subtype.val_injective⟩
        IsLSVLIWVRefine T τ S₂ w_mid P₂ w_out) :
      IsLSVLIWVRefine T τ S w_in (P₁ ∪ P₂) w_out

/-- Top-level operational specification of the recursive Left Singular Vector clustering algorithm
with Left-Iterative Weight Vector updates on an input index set `S : Finset ι`: returns `∅` and
leaves `w_in` unchanged if no initial split occurs (`S.card ≤ 1` or
`secondSmallestLaplacianSV T S > τ`), and otherwise splits `S` along a mixed-sign unit left
singular vector `u`, updates `w_in` on `S` to `|u|`, and refines `S₁` then `S₂` sequentially via
`IsLSVLIWVRefine` to return `P₁ ∪ P₂`. -/
inductive IsLSVLIWVRun {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℝ) (τ : ℝ) :
    Finset ι → (ι → ℝ) → Finset (Finset ι) → (ι → ℝ) → Prop
  | stop (S : Finset ι) (w : ι → ℝ)
      (hstop : S.card ≤ 1 ∨ τ < secondSmallestLaplacianSV T S) :
      IsLSVLIWVRun T τ S w ∅ w
  | split (S : Finset ι) (w_in w_mid w_out : ι → ℝ)
      (u : S → ℝ) (P₁ P₂ : Finset (Finset ι))
      (hcard : 2 ≤ S.card)
      (hσ : secondSmallestLaplacianSV T S ≤ τ)
      (hu_norm : ∑ x : S, u x ^ 2 = 1)
      (hu_sv :
        let M : Matrix S S ℝ :=
          dnf (T.submatrix (fun x : S ↦ x.1) (fun x : S ↦ x.1))
        ((1 - M) * (1 - M)ᵀ) *ᵥ u = (secondSmallestLaplacianSV T S ^ 2) • u)
      (hu_pos : ∃ x : S, 0 < u x)
      (hu_neg : ∃ x : S, u x < 0)
      (hrun₁ :
        let S₁ : Finset ι :=
          (S.attach.filter fun x ↦ 0 < u x).map ⟨Subtype.val, Subtype.val_injective⟩
        let w₁ : ι → ℝ := fun i ↦ if hi : i ∈ S then |u ⟨i, hi⟩| else w_in i
        IsLSVLIWVRefine T τ S₁ w₁ P₁ w_mid)
      (hrun₂ :
        let S₂ : Finset ι :=
          (S.attach.filter fun x ↦ u x < 0).map ⟨Subtype.val, Subtype.val_injective⟩
        IsLSVLIWVRefine T τ S₂ w_mid P₂ w_out) :
      IsLSVLIWVRun T τ S w_in (P₁ ∪ P₂) w_out

/-- Every cluster returned by `IsLSVLIWVRefine` is contained in the input index set `S`. -/
theorem IsLSVLIWVRefine.subset_input {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} {τ : ℝ} {S : Finset ι} {w_in w_out : ι → ℝ} {P : Finset (Finset ι)}
    (h : IsLSVLIWVRefine T τ S w_in P w_out) :
    ∀ C ∈ P, C ⊆ S := by
  induction h with
  | stop _ _ _ =>
    intro C hC
    rw [Finset.mem_singleton.mp hC]
  | split S w_in w_mid w_out u P₁ P₂ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    intro C hC
    rcases Finset.mem_union.mp hC with hC₁ | hC₂
    · intro x hx
      have hx₁ := ih₁ C hC₁ hx
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
        Function.Embedding.coeFn_mk] at hx₁
      obtain ⟨y, _, rfl⟩ := hx₁
      exact y.2
    · intro x hx
      have hx₂ := ih₂ C hC₂ hx
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
        Function.Embedding.coeFn_mk] at hx₂
      obtain ⟨y, _, rfl⟩ := hx₂
      exact y.2

/-- If `S` is nonempty, `IsLSVLIWVRefine` returns a nonempty set of nonempty clusters. -/
theorem IsLSVLIWVRefine.nonempty_clusters {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} {τ : ℝ} {S : Finset ι} {w_in w_out : ι → ℝ} {P : Finset (Finset ι)}
    (h : IsLSVLIWVRefine T τ S w_in P w_out) (hS : S.Nonempty) :
    P.Nonempty ∧ ∀ C ∈ P, C.Nonempty := by
  induction h with
  | stop S _ _ =>
    exact ⟨Finset.singleton_nonempty S, fun C hC ↦ Finset.mem_singleton.mp hC ▸ hS⟩
  | split S w_in w_mid w_out u P₁ P₂ _ _ _ _ hu_pos hu_neg _ _ ih₁ ih₂ =>
    obtain ⟨x₁, hx₁⟩ := hu_pos
    obtain ⟨x₂, hx₂⟩ := hu_neg
    have hS₁ : ((S.attach.filter fun x ↦ 0 < u x).map
        ⟨Subtype.val, Subtype.val_injective⟩).Nonempty :=
      ⟨x₁.1, Finset.mem_map.mpr ⟨x₁, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hx₁⟩, rfl⟩⟩
    have hS₂ : ((S.attach.filter fun x ↦ u x < 0).map
        ⟨Subtype.val, Subtype.val_injective⟩).Nonempty :=
      ⟨x₂.1, Finset.mem_map.mpr ⟨x₂, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hx₂⟩, rfl⟩⟩
    obtain ⟨hP₁_ne, hP₁_mem⟩ := ih₁ hS₁
    obtain ⟨_, hP₂_mem⟩ := ih₂ hS₂
    refine ⟨hP₁_ne.mono Finset.subset_union_left, fun C hC ↦ ?_⟩
    rcases Finset.mem_union.mp hC with h1 | h2
    · exact hP₁_mem C h1
    · exact hP₂_mem C h2

/-- All clusters returned by `IsLSVLIWVRefine` are pairwise disjoint. -/
theorem IsLSVLIWVRefine.disjoint_clusters {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} {τ : ℝ} {S : Finset ι} {w_in w_out : ι → ℝ} {P : Finset (Finset ι)}
    (h : IsLSVLIWVRefine T τ S w_in P w_out) :
    (P : Set (Finset ι)).PairwiseDisjoint id := by
  induction h with
  | stop _ _ _ => simp
  | split S w_in w_mid w_out u P₁ P₂ _ _ _ _ _ _ hrun₁ hrun₂ ih₁ ih₂ =>
    intro C₁ hC₁ C₂ hC₂ hne
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hC₁ hC₂
    rcases hC₁ with h1 | h1 <;> rcases hC₂ with h2 | h2
    · exact ih₁ h1 h2 hne
    · refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      have hxS₁ := hrun₁.subset_input C₁ h1 hx₁
      have hxS₂ := hrun₂.subset_input C₂ h2 hx₂
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
        Function.Embedding.coeFn_mk] at hxS₁ hxS₂
      obtain ⟨y₁, hy₁, rfl⟩ := hxS₁
      obtain ⟨y₂, hy₂, heq⟩ := hxS₂
      have hy : y₁ = y₂ := Subtype.ext heq.symm
      subst hy
      linarith
    · refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      have hxS₁ := hrun₂.subset_input C₁ h1 hx₁
      have hxS₂ := hrun₁.subset_input C₂ h2 hx₂
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
        Function.Embedding.coeFn_mk] at hxS₁ hxS₂
      obtain ⟨y₁, hy₁, rfl⟩ := hxS₁
      obtain ⟨y₂, hy₂, heq⟩ := hxS₂
      have hy : y₁ = y₂ := Subtype.ext heq.symm
      subst hy
      linarith
    · exact ih₂ h1 h2 hne

/-- `IsLSVLIWVRefine` preserves nonnegativity of the weight vector `w`. -/
theorem IsLSVLIWVRefine.nonneg_weight {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} {τ : ℝ} {S : Finset ι} {w_in w_out : ι → ℝ} {P : Finset (Finset ι)}
    (h : IsLSVLIWVRefine T τ S w_in P w_out) (hw : ∀ i, 0 ≤ w_in i) :
    ∀ i, 0 ≤ w_out i := by
  induction h with
  | stop _ _ _ => exact hw
  | split S w_in w_mid w_out u P₁ P₂ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    refine ih₂ (ih₁ fun i ↦ ?_)
    dsimp only
    split_ifs
    · exact abs_nonneg _
    · exact hw i

/-- `IsLSVLIWVRefine` leaves `w` unchanged outside `S`. -/
theorem IsLSVLIWVRefine.eq_outside {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} {τ : ℝ} {S : Finset ι} {w_in w_out : ι → ℝ} {P : Finset (Finset ι)}
    (h : IsLSVLIWVRefine T τ S w_in P w_out) {i : ι} (hi : i ∉ S) :
    w_out i = w_in i := by
  induction h with
  | stop _ _ _ => rfl
  | split S w_in w_mid w_out u P₁ P₂ _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    have hi₁ : i ∉ (S.attach.filter fun x ↦ 0 < u x).map
        ⟨Subtype.val, Subtype.val_injective⟩ := by
      simp [hi]
    have hi₂ : i ∉ (S.attach.filter fun x ↦ u x < 0).map
        ⟨Subtype.val, Subtype.val_injective⟩ := by
      simp [hi]
    rw [ih₂ hi₂, ih₁ hi₁]
    simp [hi]

/-- If `w_in` is strictly positive on `S`, then every state belonging to a cluster returned by
`IsLSVLIWVRefine` has strictly positive entry in `w_out`. -/
theorem IsLSVLIWVRefine.pos_weight_of_mem_cluster {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} {τ : ℝ} {S : Finset ι} {w_in w_out : ι → ℝ} {P : Finset (Finset ι)}
    (h : IsLSVLIWVRefine T τ S w_in P w_out) (hw : ∀ i ∈ S, 0 < w_in i) :
    ∀ C ∈ P, ∀ i ∈ C, 0 < w_out i := by
  induction h with
  | stop S _ _ =>
    intro C hC i hiC
    rw [Finset.mem_singleton.mp hC] at hiC
    exact hw i hiC
  | split S w_in w_mid w_out u P₁ P₂ _ _ _ _ _ _ hrun₁ hrun₂ ih₁ ih₂ =>
    have hw₁ : ∀ i ∈ (S.attach.filter fun x ↦ 0 < u x).map ⟨Subtype.val, Subtype.val_injective⟩,
        0 < (if hi : i ∈ S then |u ⟨i, hi⟩| else w_in i) := by
      intro i hiS₁
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
        Function.Embedding.coeFn_mk] at hiS₁
      obtain ⟨y, hy, rfl⟩ := hiS₁
      simp [y.2, abs_pos_of_pos hy]
    have hw₂ : ∀ i ∈ (S.attach.filter fun x ↦ u x < 0).map ⟨Subtype.val, Subtype.val_injective⟩,
        0 < w_mid i := by
      intro i hiS₂
      have hi_not_S₁ : i ∉ (S.attach.filter fun x ↦ 0 < u x).map
          ⟨Subtype.val, Subtype.val_injective⟩ := by
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
          Function.Embedding.coeFn_mk] at hiS₂ ⊢
        rintro ⟨y₁, hy₁, rfl⟩
        obtain ⟨y₂, hy₂, heq⟩ := hiS₂
        have hyy : y₁ = y₂ := Subtype.ext heq.symm
        subst hyy
        linarith
      rw [hrun₁.eq_outside hi_not_S₁]
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
        Function.Embedding.coeFn_mk] at hiS₂
      obtain ⟨y, hy, rfl⟩ := hiS₂
      simp [y.2, abs_pos_of_neg hy]
    intro C hC i hiC
    rcases Finset.mem_union.mp hC with hC₁ | hC₂
    · have hiS₁ := hrun₁.subset_input C hC₁ hiC
      have hiS₂ : i ∉ (S.attach.filter fun x ↦ u x < 0).map
          ⟨Subtype.val, Subtype.val_injective⟩ := by
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
          Function.Embedding.coeFn_mk] at hiS₁ ⊢
        rintro ⟨y, hy, rfl⟩
        obtain ⟨y', hy', heq⟩ := hiS₁
        have hyy : y = y' := Subtype.ext heq.symm
        subst hyy
        linarith
      rw [hrun₂.eq_outside hiS₂]
      exact ih₁ hw₁ C hC₁ i hiC
    · exact ih₂ hw₂ C hC₂ i hiC

/-- Every cluster returned by `IsLSVLIWVRun` is contained in the input index set `S`. -/
theorem IsLSVLIWVRun.subset_input {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} {τ : ℝ} {S : Finset ι} {w_in w_out : ι → ℝ} {P : Finset (Finset ι)}
    (h : IsLSVLIWVRun T τ S w_in P w_out) :
    ∀ C ∈ P, C ⊆ S := by
  induction h with
  | stop _ =>
    intro C hC
    simp at hC
  | split w_mid w_out u P₁ P₂ _ _ _ _ _ _ hrun₁ hrun₂ =>
    intro C hC
    rcases Finset.mem_union.mp hC with hC₁ | hC₂
    · intro x hx
      have hx₁ := hrun₁.subset_input C hC₁ hx
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
        Function.Embedding.coeFn_mk] at hx₁
      obtain ⟨y, _, rfl⟩ := hx₁
      exact y.2
    · intro x hx
      have hx₂ := hrun₂.subset_input C hC₂ hx
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
        Function.Embedding.coeFn_mk] at hx₂
      obtain ⟨y, _, rfl⟩ := hx₂
      exact y.2

/-- Every cluster returned by `IsLSVLIWVRun` is nonempty. -/
theorem IsLSVLIWVRun.nonempty_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} {τ : ℝ} {S : Finset ι} {w_in w_out : ι → ℝ} {P : Finset (Finset ι)}
    (h : IsLSVLIWVRun T τ S w_in P w_out) :
    ∀ C ∈ P, C.Nonempty := by
  induction h with
  | stop _ =>
    intro C hC
    simp at hC
  | split w_mid w_out u P₁ P₂ _ _ _ _ hu_pos hu_neg hrun₁ hrun₂ =>
    obtain ⟨x₁, hx₁⟩ := hu_pos
    obtain ⟨x₂, hx₂⟩ := hu_neg
    have hS₁ : ((S.attach.filter fun x ↦ 0 < u x).map
        ⟨Subtype.val, Subtype.val_injective⟩).Nonempty :=
      ⟨x₁.1, Finset.mem_map.mpr ⟨x₁, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hx₁⟩, rfl⟩⟩
    have hS₂ : ((S.attach.filter fun x ↦ u x < 0).map
        ⟨Subtype.val, Subtype.val_injective⟩).Nonempty :=
      ⟨x₂.1, Finset.mem_map.mpr ⟨x₂, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hx₂⟩, rfl⟩⟩
    intro C hC
    rcases Finset.mem_union.mp hC with h1 | h2
    · exact (hrun₁.nonempty_clusters hS₁).2 C h1
    · exact (hrun₂.nonempty_clusters hS₂).2 C h2

/-- All clusters returned by `IsLSVLIWVRun` are pairwise disjoint. -/
theorem IsLSVLIWVRun.disjoint_clusters {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} {τ : ℝ} {S : Finset ι} {w_in w_out : ι → ℝ} {P : Finset (Finset ι)}
    (h : IsLSVLIWVRun T τ S w_in P w_out) :
    (P : Set (Finset ι)).PairwiseDisjoint id := by
  induction h with
  | stop _ => simp
  | split w_mid w_out u P₁ P₂ _ _ _ _ _ _ hrun₁ hrun₂ =>
    intro C₁ hC₁ C₂ hC₂ hne
    simp only [Finset.coe_union, Set.mem_union, Finset.mem_coe] at hC₁ hC₂
    rcases hC₁ with h1 | h1 <;> rcases hC₂ with h2 | h2
    · exact hrun₁.disjoint_clusters h1 h2 hne
    · refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      have hxS₁ := hrun₁.subset_input C₁ h1 hx₁
      have hxS₂ := hrun₂.subset_input C₂ h2 hx₂
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
        Function.Embedding.coeFn_mk] at hxS₁ hxS₂
      obtain ⟨y₁, hy₁, rfl⟩ := hxS₁
      obtain ⟨y₂, hy₂, heq⟩ := hxS₂
      have hy : y₁ = y₂ := Subtype.ext heq.symm
      subst hy
      linarith
    · refine Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      have hxS₁ := hrun₂.subset_input C₁ h1 hx₁
      have hxS₂ := hrun₁.subset_input C₂ h2 hx₂
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
        Function.Embedding.coeFn_mk] at hxS₁ hxS₂
      obtain ⟨y₁, hy₁, rfl⟩ := hxS₁
      obtain ⟨y₂, hy₂, heq⟩ := hxS₂
      have hy : y₁ = y₂ := Subtype.ext heq.symm
      subst hy
      linarith
    · exact hrun₂.disjoint_clusters h1 h2 hne

/-- `IsLSVLIWVRun` preserves nonnegativity of the weight vector `w`. -/
theorem IsLSVLIWVRun.nonneg_weight {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} {τ : ℝ} {S : Finset ι} {w_in w_out : ι → ℝ} {P : Finset (Finset ι)}
    (h : IsLSVLIWVRun T τ S w_in P w_out) (hw : ∀ i, 0 ≤ w_in i) :
    ∀ i, 0 ≤ w_out i := by
  induction h with
  | stop _ => exact hw
  | split w_mid w_out u P₁ P₂ _ _ _ _ _ _ hrun₁ hrun₂ =>
    refine hrun₂.nonneg_weight (hrun₁.nonneg_weight fun i ↦ ?_)
    split_ifs
    · exact abs_nonneg _
    · exact hw i

/-- `IsLSVLIWVRun` leaves `w` unchanged outside `S`. -/
theorem IsLSVLIWVRun.eq_outside {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} {τ : ℝ} {S : Finset ι} {w_in w_out : ι → ℝ} {P : Finset (Finset ι)}
    (h : IsLSVLIWVRun T τ S w_in P w_out) {i : ι} (hi : i ∉ S) :
    w_out i = w_in i := by
  induction h with
  | stop _ => rfl
  | split w_mid w_out u P₁ P₂ _ _ _ _ _ _ hrun₁ hrun₂ =>
    have hi₁ : i ∉ (S.attach.filter fun x ↦ 0 < u x).map
        ⟨Subtype.val, Subtype.val_injective⟩ := by
      simp [hi]
    have hi₂ : i ∉ (S.attach.filter fun x ↦ u x < 0).map
        ⟨Subtype.val, Subtype.val_injective⟩ := by
      simp [hi]
    rw [hrun₂.eq_outside hi₂, hrun₁.eq_outside hi₁]
    simp only [hi, ↓reduceDIte]

/-- Every state belonging to a cluster returned by `IsLSVLIWVRun` has strictly positive entry in
`w_out`. -/
theorem IsLSVLIWVRun.pos_weight_of_mem_cluster {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Matrix ι ι ℝ} {τ : ℝ} {S : Finset ι} {w_in w_out : ι → ℝ} {P : Finset (Finset ι)}
    (h : IsLSVLIWVRun T τ S w_in P w_out) :
    ∀ C ∈ P, ∀ i ∈ C, 0 < w_out i := by
  induction h with
  | stop _ =>
    intro C hC
    simp at hC
  | split w_mid w_out u P₁ P₂ _ _ _ _ _ _ hrun₁ hrun₂ =>
    have hw₁ : ∀ i ∈ (S.attach.filter fun x ↦ 0 < u x).map ⟨Subtype.val, Subtype.val_injective⟩,
        0 < (if hi : i ∈ S then |u ⟨i, hi⟩| else w_in i) := by
      intro i hiS₁
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
        Function.Embedding.coeFn_mk] at hiS₁
      obtain ⟨y, hy, rfl⟩ := hiS₁
      simp [y.2, abs_pos_of_pos hy]
    have hw₂ : ∀ i ∈ (S.attach.filter fun x ↦ u x < 0).map ⟨Subtype.val, Subtype.val_injective⟩,
        0 < w_mid i := by
      intro i hiS₂
      have hi_not_S₁ : i ∉ (S.attach.filter fun x ↦ 0 < u x).map
          ⟨Subtype.val, Subtype.val_injective⟩ := by
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
          Function.Embedding.coeFn_mk] at hiS₂ ⊢
        rintro ⟨y₁, hy₁, rfl⟩
        obtain ⟨y₂, hy₂, heq⟩ := hiS₂
        have hyy : y₁ = y₂ := Subtype.ext heq.symm
        subst hyy
        linarith
      rw [hrun₁.eq_outside hi_not_S₁]
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
        Function.Embedding.coeFn_mk] at hiS₂
      obtain ⟨y, hy, rfl⟩ := hiS₂
      simp [y.2, abs_pos_of_neg hy]
    intro C hC i hiC
    rcases Finset.mem_union.mp hC with hC₁ | hC₂
    · have hiS₁ := hrun₁.subset_input C hC₁ hiC
      have hiS₂ : i ∉ (S.attach.filter fun x ↦ u x < 0).map
          ⟨Subtype.val, Subtype.val_injective⟩ := by
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
          Function.Embedding.coeFn_mk] at hiS₁ ⊢
        rintro ⟨y, hy, rfl⟩
        obtain ⟨y', hy', heq⟩ := hiS₁
        have hyy : y = y' := Subtype.ext heq.symm
        subst hyy
        linarith
      rw [hrun₂.eq_outside hiS₂]
      exact hrun₁.pos_weight_of_mem_cluster hw₁ C hC₁ i hiC
    · exact hrun₂.pos_weight_of_mem_cluster hw₂ C hC₂ i hiC

/-- Concrete non-vacuity witness for `IsLSVLIWVRun`: on the completely decoupled `2 × 2` identity
transition matrix `1 : Matrix (Fin 2) (Fin 2) ℝ` at tolerance `τ = 0`, `IsLSVLIWVRun` splits
`Finset.univ` along `(1/√2, -1/√2)ᵀ`, terminates on the two singleton subclusters, and outputs
`P = {{0}, {1}}` (`P.card = 2`) with positive weight vector `(1/√2, 1/√2)ᵀ`. -/
theorem isLSVLIWVRun_witness_fin_two :
    let T : Matrix (Fin 2) (Fin 2) ℝ := 1
    let P : Finset (Finset (Fin 2)) := {{0}, {1}}
    let w_out : Fin 2 → ℝ := fun _ ↦ (Real.sqrt 2)⁻¹
    T ∈ Matrix.rowStochastic ℝ (Fin 2) ∧
      IsCompletelyDecoupled T ∧
      P.card = 2 ∧
      IsLSVLIWVRun T 0 Finset.univ 1 P w_out := by
  intro T P w_out
  have hstoch : T ∈ Matrix.rowStochastic ℝ (Fin 2) := by
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i <;> fin_cases j <;> simp [T]
    · fin_cases i <;> simp [T]
  have hdec : IsCompletelyDecoupled T := by
    rw [isCompletelyDecoupled_def]
    refine ⟨2, id, le_rfl, Function.surjective_id, fun i j hij ↦ Matrix.one_apply_ne hij,
      fun c ↦ ?_⟩
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
    · simp [T, Matrix.one_apply]; split_ifs <;> norm_num
    · rw [Finset.sum_eq_single x]
      · simp [T]
      · intro y _ hyx; exact Matrix.one_apply_ne (Subtype.coe_ne_coe.mpr hyx.symm)
      · intro hx; exact absurd (Finset.mem_univ x) hx
  have hcardP : P.card = 2 := by decide
  refine ⟨hstoch, hdec, hcardP, ?_⟩
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  let U : Finset (Fin 2) := Finset.univ
  let u : U → ℝ := fun x ↦ if x.1 = 0 then (Real.sqrt 2)⁻¹ else -(Real.sqrt 2)⁻¹
  have hsub : T.submatrix (fun x : U ↦ x.1) (fun x : U ↦ x.1) = 1 := by
    ext x y
    by_cases hxy : x = y
    · subst hxy; simp [T]
    · have hval : x.1 ≠ y.1 := Subtype.coe_ne_coe.mpr hxy
      simp [T, Matrix.one_apply_ne hval, Matrix.one_apply_ne hxy]
  have hM : dnf (T.submatrix (fun x : U ↦ x.1) (fun x : U ↦ x.1)) = 1 := by
    rw [hsub]
    refine dnf_eq_self_of_mem_rowStochastic ?_
    rw [Matrix.mem_rowStochastic_iff_sum]
    refine ⟨fun x y ↦ by simp [Matrix.one_apply]; split_ifs <;> norm_num, fun x ↦ ?_⟩
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx; exact Matrix.one_apply_ne hyx.symm
    · intro hx; exact absurd (Finset.mem_univ x) hx
  have hσ0 : secondSmallestLaplacianSV T U = 0 := by
    simp [secondSmallestLaplacianSV, hM]
  have hu_norm : ∑ x : U, u x ^ 2 = 1 := by
    have hinv_sq : ((Real.sqrt 2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
      rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
    rw [show (Finset.univ : Finset U) = Finset.univ.attach from rfl,
      Finset.sum_attach _ (fun i : Fin 2 ↦
        (if i = 0 then (Real.sqrt 2)⁻¹ else -(Real.sqrt 2)⁻¹) ^ 2),
      Fin.sum_univ_two]
    simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, neg_sq, hinv_sq]
    norm_num
  have hu_sv :
      let M := dnf (T.submatrix (fun x : U ↦ x.1) (fun x : U ↦ x.1))
      ((1 - M) * (1 - M)ᵀ) *ᵥ u = (secondSmallestLaplacianSV T U ^ 2) • u := by
    dsimp only
    rw [hM, sub_self, zero_mul, Matrix.zero_mulVec, hσ0, zero_pow (by decide), zero_smul]
  have hS₁_eq :
      ((U.attach.filter fun x : U ↦ 0 < u x).map ⟨Subtype.val, Subtype.val_injective⟩) =
        ({0} : Finset (Fin 2)) := by
    ext i
    fin_cases i <;> simp [U, u, hsqrt2_pos, not_lt_of_ge hsqrt2_pos.le]
  have hS₂_eq :
      ((U.attach.filter fun x : U ↦ u x < 0).map ⟨Subtype.val, Subtype.val_injective⟩) =
        ({1} : Finset (Fin 2)) := by
    ext i
    fin_cases i <;> simp [U, u, hsqrt2_pos, not_lt_of_ge hsqrt2_pos.le]
  have hw₁_eq :
      (fun i : Fin 2 ↦ if hi : i ∈ U then |u ⟨i, hi⟩| else (1 : Fin 2 → ℝ) i) = w_out := by
    ext i
    fin_cases i <;> simp [U, u, w_out, abs_of_pos hsqrt2_pos]
  have hP_eq : ({({0} : Finset (Fin 2))} ∪ {({1} : Finset (Fin 2))}) = P := by rfl
  rw [← hP_eq]
  refine IsLSVLIWVRun.split U 1 w_out w_out u {{0}} {{1}}
    (by decide) (by rw [hσ0]) hu_norm hu_sv
    ⟨⟨0, Finset.mem_univ 0⟩, by simp [u, hsqrt2_pos]⟩
    ⟨⟨1, Finset.mem_univ 1⟩, by simp [u, hsqrt2_pos]⟩ ?_ ?_
  · dsimp only
    rw [hS₁_eq, hw₁_eq]
    exact IsLSVLIWVRefine.stop {0} w_out (Or.inl (by decide))
  · dsimp only
    rw [hS₂_eq]
    exact IsLSVLIWVRefine.stop {1} w_out (Or.inl (by decide))

private def courtoisNum (i j : Fin 8) : ℕ :=
  match i.1, j.1 with
  | 0, 0 => 85000 | 0, 2 => 14900 | 0, 3 => 90
  | 0, 5 => 5     | 0, 7 => 5
  | 1, 0 => 10000 | 1, 1 => 65000 | 1, 2 => 24900
  | 1, 4 => 90    | 1, 5 => 5     | 1, 7 => 5
  | 2, 0 => 10000 | 2, 1 => 80000 | 2, 2 => 9960
  | 2, 3 => 30    | 2, 6 => 10
  | 3, 1 => 40    | 3, 3 => 70000 | 3, 4 => 29950
  | 3, 6 => 10
  | 4, 0 => 50    | 4, 2 => 40    | 4, 3 => 39900
  | 4, 4 => 60000 | 4, 5 => 10
  | 5, 1 => 5     | 5, 4 => 5     | 5, 5 => 60000
  | 5, 6 => 24990 | 5, 7 => 15000
  | 6, 0 => 3     | 6, 2 => 3     | 6, 3 => 4
  | 6, 5 => 10000 | 6, 6 => 80000 | 6, 7 => 9990
  | 7, 1 => 5     | 7, 4 => 5     | 7, 5 => 19990
  | 7, 6 => 25000 | 7, 7 => 55000
  | _, _ => 0

/-- The `8 × 8` Courtois benchmark stochastic transition matrix (with Courtois's `(6,2)` entry
typo corrected to `0.00005` as in the source example). -/
noncomputable def courtoisMatrix : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j : Fin 8 ↦ (courtoisNum i j : ℝ) / 100000

/-- `courtoisMatrix` is row-stochastic. -/
theorem courtoisMatrix_mem_rowStochastic :
    courtoisMatrix ∈ Matrix.rowStochastic ℝ (Fin 8) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ div_nonneg (Nat.cast_nonneg _) (by norm_num), fun i ↦ ?_⟩
  simp only [courtoisMatrix, Matrix.of_apply, ← Finset.sum_div, ← Nat.cast_sum]
  rw [(by decide : ∀ i : Fin 8, ∑ j : Fin 8, courtoisNum i j = 100000) i]
  norm_num

/-- `courtoisMatrix` is irreducible (strongly connected positive-entry support digraph). -/
theorem courtoisMatrix_isIrreducible : courtoisMatrix.IsIrreducible := by
  have hnonneg : ∀ i j, 0 ≤ courtoisMatrix i j :=
    fun i j ↦ Matrix.nonneg_of_mem_rowStochastic courtoisMatrix_mem_rowStochastic
  rw [Matrix.isIrreducible_iff_isStronglyConnected_supportDigraph hnonneg]
  intro i j
  have hadj : ∀ a b : Fin 8, 0 < courtoisNum a b → courtoisMatrix.supportDigraph.Adj a b :=
    fun a b h ↦ div_pos (Nat.cast_pos.mpr h) (by norm_num)
  have h01 := hadj 0 2 (by decide)
  have h21 := hadj 2 1 (by decide)
  have h10 := hadj 1 0 (by decide)
  have h03 := hadj 0 3 (by decide)
  have h34 := hadj 3 4 (by decide)
  have h40 := hadj 4 0 (by decide)
  have h05 := hadj 0 5 (by decide)
  have h56 := hadj 5 6 (by decide)
  have h67 := hadj 6 7 (by decide)
  have h75 := hadj 7 5 (by decide)
  have h60 := hadj 6 0 (by decide)
  have h_from0 : ∀ b : Fin 8, Relation.ReflTransGen courtoisMatrix.supportDigraph.Adj 0 b := by
    intro b
    fin_cases b
    · exact .refl
    · exact (Relation.ReflTransGen.single h01).tail h21
    · exact Relation.ReflTransGen.single h01
    · exact Relation.ReflTransGen.single h03
    · exact (Relation.ReflTransGen.single h03).tail h34
    · exact Relation.ReflTransGen.single h05
    · exact (Relation.ReflTransGen.single h05).tail h56
    · exact ((Relation.ReflTransGen.single h05).tail h56).tail h67
  have h_to0 : ∀ a : Fin 8, Relation.ReflTransGen courtoisMatrix.supportDigraph.Adj a 0 := by
    intro a
    fin_cases a
    · exact .refl
    · exact Relation.ReflTransGen.single h10
    · exact (Relation.ReflTransGen.single h21).tail h10
    · exact (Relation.ReflTransGen.single h34).tail h40
    · exact Relation.ReflTransGen.single h40
    · exact (Relation.ReflTransGen.single h56).tail h60
    · exact Relation.ReflTransGen.single h60
    · exact ((Relation.ReflTransGen.single h75).tail h56).tail h60
  exact (h_to0 i).trans (h_from0 j)

end AlgorithmAndLIWV

/-! ### 6. Two-Mode Bipartite Random Walk Matrix and Assignment Clustering Error -/

section TwoModeAndClusterError

/-- The `(m + n) × (m + n)` transition matrix of a random walk on the bipartite graph with
biadjacency matrix `D : Matrix m n ℝ`, normalizing each row of `[[0, D], [Dᵀ, 0]]` by its row sum
(and defaulting to the uniform row `(card (m ⊕ n))⁻¹` on isolated vertices). -/
@[expose] noncomputable def bipartiteWalkMatrix {m n : Type*} [Fintype m] [Fintype n]
    (D : Matrix m n ℝ) : Matrix (m ⊕ n) (m ⊕ n) ℝ :=
  let A : Matrix (m ⊕ n) (m ⊕ n) ℝ := Matrix.fromBlocks 0 D Dᵀ 0
  Matrix.of fun i j : m ⊕ n ↦
    let r : ℝ := ∑ k : m ⊕ n, A i k
    if r = 0 then (Fintype.card (m ⊕ n) : ℝ)⁻¹ else A i j / r

/-- Definitional unfolding of `bipartiteWalkMatrix`. -/
theorem bipartiteWalkMatrix_def {m n : Type*} [Fintype m] [Fintype n] (D : Matrix m n ℝ) :
    bipartiteWalkMatrix D =
      let A : Matrix (m ⊕ n) (m ⊕ n) ℝ := Matrix.fromBlocks 0 D Dᵀ 0
      Matrix.of fun i j : m ⊕ n ↦
        let r : ℝ := ∑ k : m ⊕ n, A i k
        if r = 0 then (Fintype.card (m ⊕ n) : ℝ)⁻¹ else A i j / r := rfl

/-- For any entrywise nonnegative biadjacency matrix `D`, `bipartiteWalkMatrix D` is
row-stochastic. -/
theorem bipartiteWalkMatrix_mem_rowStochastic {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n] {D : Matrix m n ℝ} (hD : ∀ i j, 0 ≤ D i j) :
    bipartiteWalkMatrix D ∈ Matrix.rowStochastic ℝ (m ⊕ n) := by
  let A : Matrix (m ⊕ n) (m ⊕ n) ℝ := Matrix.fromBlocks 0 D Dᵀ 0
  have hA : ∀ i j, 0 ≤ A i j := by
    intro i j
    rcases i with i | i <;> rcases j with j | j <;> simp [A, hD]
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · dsimp only [bipartiteWalkMatrix, Matrix.of_apply]
    split_ifs
    · exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · exact div_nonneg (hA i j) (Finset.sum_nonneg fun k _ ↦ hA i k)
  · cases isEmpty_or_nonempty (m ⊕ n) with
    | inl _ => exact isEmptyElim i
    | inr _ =>
      have hne : (Fintype.card (m ⊕ n) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      by_cases hr : ∑ k : m ⊕ n, A i k = 0
      · have hrow : ∀ j, bipartiteWalkMatrix D i j = (Fintype.card (m ⊕ n) : ℝ)⁻¹ := by
          intro j
          dsimp only [bipartiteWalkMatrix, Matrix.of_apply, A]
          split_ifs with h
          · rfl
          · exact absurd hr h
        simp only [hrow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hne]
      · have hrow : ∀ j, bipartiteWalkMatrix D i j = A i j / ∑ k : m ⊕ n, A i k := by
          intro j
          dsimp only [bipartiteWalkMatrix, Matrix.of_apply, A]
          split_ifs with h
          · exact absurd h hr
          · rfl
        simp only [hrow, ← Finset.sum_div]
        exact div_self hr

/-- Cardinality `|(A \ B) ∪ (B \ A)|` of the symmetric difference of two finite sets `A` and `B`. -/
@[expose] def symmDiffCard {ι : Type*} [DecidableEq ι] (A B : Finset ι) : ℕ :=
  ((A \ B) ∪ (B \ A)).card

/-- Definitional unfolding of `symmDiffCard`. -/
theorem symmDiffCard_def {ι : Type*} [DecidableEq ι] (A B : Finset ι) :
    symmDiffCard A B = ((A \ B) ∪ (B \ A)).card := rfl

@[simp]
theorem symmDiffCard_self {ι : Type*} [DecidableEq ι] (A : Finset ι) :
    symmDiffCard A A = 0 := by
  simp [symmDiffCard]

theorem symmDiffCard_comm {ι : Type*} [DecidableEq ι] (A B : Finset ι) :
    symmDiffCard A B = symmDiffCard B A := by
  simp [symmDiffCard, Finset.union_comm]

@[simp]
theorem symmDiffCard_eq_zero_iff {ι : Type*} [DecidableEq ι] (A B : Finset ι) :
    symmDiffCard A B = 0 ↔ A = B := by
  simp only [symmDiffCard, Finset.card_eq_zero, Finset.union_eq_empty,
    Finset.sdiff_eq_empty_iff_subset]
  exact ⟨fun ⟨h1, h2⟩ ↦ Finset.Subset.antisymm h1 h2,
    fun h ↦ by subst h; exact ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩⟩

/-- Optimal assignment clustering error
`err(C₁, …, Cₗ; C'₁, …, C'ₗ) = (1/2) min_{π ∈ Sₗ} ∑ j w(π j, j)` measuring the minimum number of
misclassified elements over all bijective cluster assignments. -/
@[expose] def clusterError {ι : Type*} [DecidableEq ι] (l : ℕ) (C C' : Fin l → Finset ι) : ℚ :=
  ((Finset.univ.inf' Finset.univ_nonempty
    fun π : Equiv.Perm (Fin l) ↦ ∑ j : Fin l, symmDiffCard (C (π j)) (C' j) : ℕ) : ℚ) / 2

/-- Definitional unfolding of `clusterError`. -/
theorem clusterError_def {ι : Type*} [DecidableEq ι] (l : ℕ) (C C' : Fin l → Finset ι) :
    clusterError l C C' =
      ((Finset.univ.inf' Finset.univ_nonempty
        fun π : Equiv.Perm (Fin l) ↦ ∑ j : Fin l, symmDiffCard (C (π j)) (C' j) : ℕ) : ℚ) / 2 := rfl

theorem clusterError_nonneg {ι : Type*} [DecidableEq ι] (l : ℕ) (C C' : Fin l → Finset ι) :
    0 ≤ clusterError l C C' := by
  rw [clusterError_def]
  positivity

@[simp]
theorem clusterError_self {ι : Type*} [DecidableEq ι] (l : ℕ) (C : Fin l → Finset ι) :
    clusterError l C C = 0 := by
  rw [clusterError_def, div_eq_zero_iff]
  left
  norm_cast
  refine le_antisymm ?_ (Nat.zero_le _)
  have hle := Finset.inf'_le (f := fun π : Equiv.Perm (Fin l) ↦ ∑ j, symmDiffCard (C (π j)) (C j))
    (Finset.mem_univ (1 : Equiv.Perm (Fin l)))
  simpa using hle

/-- `clusterError l C C' = 0` if and only if the empirical clusters `C'` are a permutation of the
ground-truth clusters `C` ("fully recovered"). -/
theorem clusterError_eq_zero_iff_perm {ι : Type*} [DecidableEq ι]
    (l : ℕ) (C C' : Fin l → Finset ι) :
    clusterError l C C' = 0 ↔ ∃ π : Equiv.Perm (Fin l), ∀ j : Fin l, C (π j) = C' j := by
  rw [clusterError_def, div_eq_zero_iff]
  simp only [OfNat.ofNat_ne_zero, or_false, Nat.cast_eq_zero, ← Nat.le_zero,
    Finset.inf'_le_iff, Finset.mem_univ, true_and]
  simp only [Nat.le_zero, Finset.sum_eq_zero_iff, symmDiffCard_eq_zero_iff,
    Finset.mem_univ, forall_true_left]

end TwoModeAndClusterError

end Papers.arxiv_2108_12658
