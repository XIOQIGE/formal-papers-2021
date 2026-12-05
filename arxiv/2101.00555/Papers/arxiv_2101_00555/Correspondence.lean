module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
William T. Redman, "On Koopman Mode Decomposition and Tensor Component Analysis", arXiv:2101.00555
(2021), https://arxiv.org/abs/2101.00555, DOI 10.1063/5.0046325. Original paper copyright (c)
2021 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.LinearAlgebra.PiTensorProduct.KruskalTheorem
public import Papers.arxiv_2101_00555.DMD
public import Papers.arxiv_2101_00555.TCA

/-!
# Correspondence between TCA and KMD (Sections III–V)

Lean 4 formalization of Kruskal uniqueness (Eq. (15), repaired with
`Matrix.kRank`), Section IV (*Correspondence between TCA and KMD*,
`CHAOS_revision_1.tex`, lines 227–262), and Section V
(*Numerical Example*, lines 263–289) of William T. Redman, *On Koopman Mode Decomposition and
Tensor Component Analysis* (`arXiv:2101.00555`):

1. **Kruskal uniqueness for TCA**: third-order bridge from `tcaReconstruct` to
   `Matrix.tripleCols`, `tca_uniqueness_of_kRank`, and a sharpness witness for the
   ordinary-rank formulation (`exists_tca_not_unique_of_rank_bound`).
2. **Correspondence between TCA and KMD (Section IV)**: Lemma 2
   (`lemma2_dmd_isOptimalTCADecomp`, snapshot-matrix form, and kernel-decoupled
   eigenbasis form `lemma2_dmd_of_eigenbasis`), Eq. (16),
   repaired Lemma 3 (`lemma3_dmd_tca_exact_of_kRank`, plus the exponential time-mode
   corollary `tca_time_mode_exponential_of_kRank`), and a sharpness witness on linearly
   consistent DMD trajectories (`exists_dmd_tca_not_unique_of_rank_bound`).
3. **Synthetic dynamical system & Section V concrete witness**: definitions
   `syntheticEigval`, `syntheticTimeMatrix`, `syntheticShiftTimeMatrix`,
   `syntheticInitMatrix`, `syntheticTensorX`, `syntheticTensorY`, and
   `syntheticOperator`, dynamical generation and Exact DMD recovery, `Matrix.kRank`
   theorems for orthonormal modes, shifted Vandermonde matrices, and 2-mode power-law
   amplitudes, and the `R = 2, n = 2, N = 100, q = 10` joint intended-domain witness
   `sectionV_joint_witness`.

## Main declarations

* Kruskal uniqueness for TCA: `tcaReconstruct_eq_sum_outerProd_tripleCols`,
  `cpRank_tcaReconstruct_eq_of_kRank`, `tca_uniqueness_of_kRank`,
  `tca_optimal_eq_perm_scale_of_kRank`, `exists_tca_not_unique_of_rank_bound`.
* Section IV correspondence: `stackFrontalSlices_frontalSlice`,
  `frontalSlice_tcaReconstruct`, `tcaReconstruct_dmd_eq_of_isLinearlyConsistent`,
  `lemma2_dmd_isOptimalTCADecomp`, `lemma2_dmd_snapshot_isOptimalTCADecomp`,
  `lemma2_dmd_of_eigenbasis`, `lemma2_dmd_of_isLinearlyConsistent_eigenbasis`,
  `general_tca_kmd_comp`, `lemma3_dmd_tca_exact_of_kRank`,
  `lemma3_dmd_tca_exact_of_cpRank_kRank`, `lemma3_dmd_tca_exact_of_reconstruct_kRank`,
  `tca_time_mode_exponential_of_kRank`, `exists_dmd_tca_not_unique_of_rank_bound`.
* Section V synthetic system & witness: `syntheticEigval`, `syntheticTimeMatrix`,
  `syntheticShiftTimeMatrix`, `syntheticInitMatrix`, `syntheticTensorX`,
  `syntheticTensorY`, `syntheticOperator`,
  `syntheticOperator_mul_frontalSlice`, `isLinearlyConsistent_synthetic`,
  `rank_hcatSlices_syntheticTensorX_eq`, `exactDMD_synthetic_eq_syntheticOperator`,
  `exactDMD_synthetic_eq_of_eq_dim`, `kRank_eq_of_conjTranspose_mul_self_eq_one`,
  `kRank_syntheticTimeMatrix`, `kRank_syntheticShiftTimeMatrix`,
  `kRank_syntheticInitMatrix_two`, `sectionVAlpha`, `sectionVBeta`,
  `sectionVGamma`, `sectionVXInit`, `sectionVModeVec`, `sectionVLam`,
  `sectionV_joint_witness`.

## Source correspondence

Corresponds to `CHAOS_revision_1.tex`:
* Eq. (15) (lines 217–220): `tca_uniqueness_of_kRank`,
  `exists_tca_not_unique_of_rank_bound`.
* Eq. (16) (lines 227–235): `general_tca_kmd_comp`.
* Lemma 2 (lines 237–239): `lemma2_dmd_isOptimalTCADecomp`,
  `lemma2_dmd_snapshot_isOptimalTCADecomp`, `lemma2_dmd_of_eigenbasis`.
* Eq. (17) & Lemma 3 (lines 241–258): `lemma3_dmd_tca_exact_of_kRank`,
  `lemma3_dmd_tca_exact_of_cpRank_kRank`, `tca_time_mode_exponential_of_kRank`,
  `exists_dmd_tca_not_unique_of_rank_bound`.
* Section V (lines 263–289): `syntheticEigval`–`syntheticOperator`,
  `syntheticOperator_mul_frontalSlice`, `exactDMD_synthetic_eq_syntheticOperator`,
  `kRank_eq_of_conjTranspose_mul_self_eq_one`, `kRank_syntheticShiftTimeMatrix`,
  `kRank_syntheticInitMatrix_two`, and `sectionV_joint_witness` (`line 280`).

## Formalization Notes

1. Eq. (15) (line 219) and Lemma 3 (line 253) state Kruskal's
   condition with ordinary matrix `rank` instead of Kruskal rank (`Matrix.kRank`). Even on
   linearly consistent DMD trajectories (`exists_dmd_tca_not_unique_of_rank_bound`),
   ordinary `rank` fails to guarantee uniqueness; `tca_uniqueness_of_kRank` and
   `lemma3_dmd_tca_exact_of_kRank` repair both statements using `Matrix.kRank`.
2. Lemma 2 (line 237) assumes `R > R*(Y)`, whereas Eq. (12) already implies
   `cpRank (stackFrontalSlices Y) ≤ R` and `IsOptimalTCADecomp` unconditionally.
3. Line 267 writes `\exp(2\pi i N \alpha_r / 10 + \beta_r / 10)` omitting `N` on `\beta_r / 10`,
   whereas line 269 defines `\bar{s}'_r = \exp(2\pi i \alpha_r / 10 + \beta_r / 10) \bar{s}_r`
   and lines 276, 280 require geometric powers `\lambda_r^t` (`lam r ^ (t.1 + 1)`).
-/

@[expose] public section

open scoped ComplexOrder

namespace Papers.arxiv_2101_00555

open Matrix

/-! ### 1. Kruskal uniqueness for TCA (Eq. (15) repaired with `kRank`) -/

section TCAKruskalUniqueness

/-- Rewrites `Matrix.tcaReconstruct A B C` as the outer-product sum of `Matrix.tripleCols A B C`. -/
theorem tcaReconstruct_eq_sum_outerProd_tripleCols {I₁ I₂ I₃ R : ℕ} {𝕜 : Type*} [CommSemiring 𝕜]
    (A : Matrix (Fin I₁) (Fin R) 𝕜) (B : Matrix (Fin I₂) (Fin R) 𝕜)
    (C : Matrix (Fin I₃) (Fin R) 𝕜) :
    tcaReconstruct A B C = ∑ r : Fin R, outerProd (tripleCols A B C r) := by
  rw [tcaReconstruct_def]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  congr 1; funext k; fin_cases k <;> rfl

/-- Under Kruskal's condition `2 * R + 2 ≤ A.kRank + B.kRank + C.kRank`, `tcaReconstruct A B C`
has CP rank `R`. -/
theorem cpRank_tcaReconstruct_eq_of_kRank {I₁ I₂ I₃ R : ℕ} {𝕜 : Type*} [Field 𝕜]
    (A : Matrix (Fin I₁) (Fin R) 𝕜) (B : Matrix (Fin I₂) (Fin R) 𝕜)
    (C : Matrix (Fin I₃) (Fin R) 𝕜) (hkr : 2 * R + 2 ≤ A.kRank + B.kRank + C.kRank) :
    cpRank (tcaReconstruct A B C) = R := by
  rw [tcaReconstruct_eq_sum_outerProd_tripleCols]
  exact cpRank_eq_of_kruskal A B C hkr

private lemma nonzero_of_mul_mul_eq_one {𝕜 : Type*} [Field 𝕜] {α β γ : 𝕜}
    (h : α * β * γ = 1) : α ≠ 0 ∧ β ≠ 0 ∧ γ ≠ 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_, fun h0 ↦ ?_⟩ <;> simp [h0] at h

/-- **Kruskal uniqueness for TCA** (Eq. (15), repaired with `Matrix.kRank`):
if `tcaReconstruct A B C = Y` and `2 * R + 2 ≤ A.kRank + B.kRank + C.kRank` over `[RCLike 𝕜]`,
then `cpRank Y = R` and every `R`-optimal TCA decomposition `(A', B', C')` of `Y` agrees with
`(A, B, C)` up to a column permutation `π : Equiv.Perm (Fin R)` and nonzero column scalings
`α, β, γ : Fin R → 𝕜` satisfying `α r * β r * γ r = 1`. -/
theorem tca_uniqueness_of_kRank {I₁ I₂ I₃ R : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {Y : ((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → 𝕜}
    {A : Matrix (Fin I₁) (Fin R) 𝕜} {B : Matrix (Fin I₂) (Fin R) 𝕜}
    {C : Matrix (Fin I₃) (Fin R) 𝕜}
    (hrec : tcaReconstruct A B C = Y)
    (hkr : 2 * R + 2 ≤ A.kRank + B.kRank + C.kRank) :
    cpRank Y = R ∧
      ∀ (A' : Matrix (Fin I₁) (Fin R) 𝕜) (B' : Matrix (Fin I₂) (Fin R) 𝕜)
        (C' : Matrix (Fin I₃) (Fin R) 𝕜),
        IsOptimalTCADecomp Y R A' B' C' →
        ∃ (π : Equiv.Perm (Fin R)) (α β γ : Fin R → 𝕜),
          (∀ r, α r ≠ 0 ∧ β r ≠ 0 ∧ γ r ≠ 0) ∧
          (∀ r, α r * β r * γ r = 1) ∧
          (∀ r, A'.col (π r) = α r • A.col r) ∧
          (∀ r, B'.col (π r) = β r • B.col r) ∧
          (∀ r, C'.col (π r) = γ r • C.col r) := by
  have hcp : cpRank Y = R := hrec ▸ cpRank_tcaReconstruct_eq_of_kRank A B C hkr
  refine ⟨hcp, fun A' B' C' hopt ↦ ?_⟩
  have hrec' : tcaReconstruct A' B' C' = Y :=
    (lemma1_optimalTCADecomp_reconstruct hcp.le hopt).1
  have heq : ∑ b : Fin R, outerProd (tripleCols A' B' C' b) =
      ∑ a : Fin R, outerProd (tripleCols A B C a) := by
    rw [← tcaReconstruct_eq_sum_outerProd_tripleCols,
      ← tcaReconstruct_eq_sum_outerProd_tripleCols, hrec', hrec]
  obtain ⟨_, _, π, α, β, γ, hprod, hA, hB, hC⟩ :=
    kruskal_uniqueness_cpDecomp A B C hkr le_rfl A' B' C' heq
  exact ⟨π, α, β, γ, fun r ↦ nonzero_of_mul_mul_eq_one (hprod r), hprod, hA, hB, hC⟩

/-- Convenience specialization of `Matrix.tca_uniqueness_of_kRank` for a fixed `R`-optimal TCA
decomposition `(A', B', C')` of `Y`. -/
theorem tca_optimal_eq_perm_scale_of_kRank {I₁ I₂ I₃ R : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {Y : ((k : Fin 3) → Fin (![I₁, I₂, I₃] k)) → 𝕜}
    {A : Matrix (Fin I₁) (Fin R) 𝕜} {B : Matrix (Fin I₂) (Fin R) 𝕜}
    {C : Matrix (Fin I₃) (Fin R) 𝕜}
    (hrec : tcaReconstruct A B C = Y)
    (hkr : 2 * R + 2 ≤ A.kRank + B.kRank + C.kRank)
    {A' : Matrix (Fin I₁) (Fin R) 𝕜} {B' : Matrix (Fin I₂) (Fin R) 𝕜}
    {C' : Matrix (Fin I₃) (Fin R) 𝕜}
    (hopt : IsOptimalTCADecomp Y R A' B' C') :
    ∃ (π : Equiv.Perm (Fin R)) (α β γ : Fin R → 𝕜),
      (∀ r, α r ≠ 0 ∧ β r ≠ 0 ∧ γ r ≠ 0) ∧
      (∀ r, α r * β r * γ r = 1) ∧
      (∀ r, A'.col (π r) = α r • A.col r) ∧
      (∀ r, B'.col (π r) = β r • B.col r) ∧
      (∀ r, C'.col (π r) = γ r • C.col r) :=
  (tca_uniqueness_of_kRank hrec hkr).2 A' B' C' hopt

end TCAKruskalUniqueness

/-! ### 2. Correspondence between TCA and KMD (Section IV) -/

section CorrespondenceSectionIV

/-- Re-stacking all `Matrix.frontalSlice`s of a third-order tensor recovers the tensor. -/
@[simp, grind =]
theorem stackFrontalSlices_frontalSlice {n m q : ℕ} {R : Type*}
    (T : ((k : Fin 3) → Fin (![n, m, q] k)) → R) :
    stackFrontalSlices (frontalSlice T) = T := by
  ext θ
  rw [stackFrontalSlices_apply]
  change T (Fin.cons (θ 0) (Fin.cons (θ 1) (Fin.cons (θ 2) finZeroElim))) = T θ
  congr 1; funext k; fin_cases k <;> rfl

/-- Extracting the `j`-th frontal slice of `Matrix.tcaReconstruct A B C`. -/
@[grind =]
theorem frontalSlice_tcaReconstruct {n m q R : ℕ} {𝕜 : Type*} [CommSemiring 𝕜]
    (A : Matrix (Fin n) (Fin R) 𝕜) (B : Matrix (Fin m) (Fin R) 𝕜)
    (C : Matrix (Fin q) (Fin R) 𝕜) (j : Fin q) (i : Fin n) (t : Fin m) :
    frontalSlice (tcaReconstruct A B C) j i t = ∑ r : Fin R, A i r * B t r * C j r := by
  rw [frontalSlice_apply, tcaReconstruct_apply]; rfl

private lemma lemma2_of_tcaReconstruct_eq {n m q R : ℕ}
    {Y : Fin q → Matrix (Fin n) (Fin m) ℂ}
    {V : Matrix (Fin n) (Fin R) ℂ} {S : Matrix (Fin m) (Fin R) ℂ}
    {Φ : Matrix (Fin q) (Fin R) ℂ} (hrec : tcaReconstruct V S Φ = stackFrontalSlices Y) :
    tcaReconstruct V S Φ = stackFrontalSlices Y ∧
      tcaError (stackFrontalSlices Y) V S Φ = 0 ∧
      cpRank (stackFrontalSlices Y) ≤ R ∧
      IsOptimalTCADecomp (stackFrontalSlices Y) R V S Φ :=
  ⟨hrec, tcaError_eq_zero_iff.mpr hrec, hrec ▸ cpRank_tcaReconstruct_le V S Φ,
    isOptimalTCADecomp_of_tcaReconstruct_eq hrec⟩

/-- In `tcaReconstruct`, the DMD mode matrices `V`, `S = dmdTimeMatrix lam m`, and `Φ`
reconstruct `stackFrontalSlices Y` under linear consistency (Eq. (12)). -/
theorem tcaReconstruct_dmd_eq_of_isLinearlyConsistent {n m q R : ℕ}
    {X Y : Fin q → Matrix (Fin n) (Fin m) ℂ} {v : Fin R → Fin n → ℂ} {lam : Fin R → ℂ}
    {φ : Fin R → Fin q → ℂ} {z₀ : Fin q → Fin n → ℂ}
    (hlc : IsLinearlyConsistent (hcatSlices X) (hcatSlices Y))
    (heig : ∀ r, exactDMD (hcatSlices X) (hcatSlices Y) *ᵥ v r = lam r • v r)
    (hz₀ : ∀ j, z₀ j = ∑ r : Fin R, φ r j • v r)
    (hXcol : ∀ j k, (X j).col k = (exactDMD (hcatSlices X) (hcatSlices Y) ^ k.1) *ᵥ z₀ j) :
    tcaReconstruct (Matrix.of fun i r ↦ v r i) (dmdTimeMatrix lam m)
        (Matrix.of fun j r ↦ φ r j) = stackFrontalSlices Y :=
  (sub_eq_zero.mp (dmd_multiple_of_isLinearlyConsistent hlc heig hz₀ hXcol)).symm

/-- **Lemma 2** (Section IV, `CHAOS_revision_1.tex:237`): when stacked trajectories `(X, Y)` are
linearly consistent with Exact DMD modes `(v, lam, φ)`, the DMD factor matrices
`V = [v_0 | ⋯ | v_{R-1}]`, `S = dmdTimeMatrix lam m`, and `Φ = [φ_0 | ⋯ | φ_{R-1}]` reconstruct
`stackFrontalSlices Y` with zero error, yield `cpRank (stackFrontalSlices Y) ≤ R`, and form an
`R`-optimal TCA decomposition of `stackFrontalSlices Y`. -/
theorem lemma2_dmd_isOptimalTCADecomp {n m q R : ℕ}
    {X Y : Fin q → Matrix (Fin n) (Fin m) ℂ} {v : Fin R → Fin n → ℂ} {lam : Fin R → ℂ}
    {φ : Fin R → Fin q → ℂ} {z₀ : Fin q → Fin n → ℂ}
    (hlc : IsLinearlyConsistent (hcatSlices X) (hcatSlices Y))
    (heig : ∀ r, exactDMD (hcatSlices X) (hcatSlices Y) *ᵥ v r = lam r • v r)
    (hz₀ : ∀ j, z₀ j = ∑ r : Fin R, φ r j • v r)
    (hXcol : ∀ j k, (X j).col k = (exactDMD (hcatSlices X) (hcatSlices Y) ^ k.1) *ᵥ z₀ j) :
    (let V : Matrix (Fin n) (Fin R) ℂ := Matrix.of fun i r ↦ v r i
    let S : Matrix (Fin m) (Fin R) ℂ := dmdTimeMatrix lam m
    let Φ : Matrix (Fin q) (Fin R) ℂ := Matrix.of fun j r ↦ φ r j
    tcaReconstruct V S Φ = stackFrontalSlices Y ∧
      tcaError (stackFrontalSlices Y) V S Φ = 0 ∧
      cpRank (stackFrontalSlices Y) ≤ R ∧
      IsOptimalTCADecomp (stackFrontalSlices Y) R V S Φ) :=
  lemma2_of_tcaReconstruct_eq (tcaReconstruct_dmd_eq_of_isLinearlyConsistent hlc heig hz₀ hXcol)

/-- Snapshot-matrix specialization of Lemma 2 for `Matrix.snapshotMatrixX` / `snapshotMatrixY`. -/
theorem lemma2_dmd_snapshot_isOptimalTCADecomp {n m q R : ℕ}
    (T : (Fin n → ℂ) → (Fin n → ℂ)) (z₀ : Fin q → Fin n → ℂ)
    {v : Fin R → Fin n → ℂ} {lam : Fin R → ℂ} {φ : Fin R → Fin q → ℂ}
    (hlc : IsLinearlyConsistent (hcatSlices fun j ↦ snapshotMatrixX T (z₀ j) m)
      (hcatSlices fun j ↦ snapshotMatrixY T (z₀ j) m))
    (heig : ∀ r, exactDMD (hcatSlices fun j ↦ snapshotMatrixX T (z₀ j) m)
      (hcatSlices fun j ↦ snapshotMatrixY T (z₀ j) m) *ᵥ v r = lam r • v r)
    (hz₀ : ∀ j, z₀ j = ∑ r : Fin R, φ r j • v r) :
    (let Y := fun j ↦ snapshotMatrixY T (z₀ j) m
    let V : Matrix (Fin n) (Fin R) ℂ := Matrix.of fun i r ↦ v r i
    let S : Matrix (Fin m) (Fin R) ℂ := dmdTimeMatrix lam m
    let Φ : Matrix (Fin q) (Fin R) ℂ := Matrix.of fun j r ↦ φ r j
    tcaReconstruct V S Φ = stackFrontalSlices Y ∧
      tcaError (stackFrontalSlices Y) V S Φ = 0 ∧
      cpRank (stackFrontalSlices Y) ≤ R ∧
      IsOptimalTCADecomp (stackFrontalSlices Y) R V S Φ) :=
  lemma2_of_tcaReconstruct_eq
    (sub_eq_zero.mp (dmd_multiple_of_snapshotMatrix_isLinearlyConsistent T z₀ hlc heig hz₀)).symm

/-- **Kernel-decoupled eigenbasis form of Lemma 2**: if `A : Matrix (Fin n) (Fin n) ℂ` admits a
full eigenbasis partitioned into `R` nonzero-eigenvalue modes `(v, lam)` and `k` kernel modes `w`
(`R + k = n`), then `A.rank = R` and for arbitrary initial states `z₀ : Fin q → Fin n → ℂ` (even
outside `range A`), there exist mode amplitudes `φ : Fin R → Fin q → ℂ` yielding an exact
`R`-optimal TCA decomposition of `stackFrontalSlices Y`. -/
theorem lemma2_dmd_of_eigenbasis {n m q R k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {X Y : Fin q → Matrix (Fin n) (Fin m) ℂ} {v : Fin R → Fin n → ℂ} {lam : Fin R → ℂ}
    {w : Fin k → Fin n → ℂ} (hRk : R + k = n) (hli : LinearIndependent ℂ (Sum.elim v w))
    (hv : ∀ r, A *ᵥ v r = lam r • v r) (hlam : ∀ r, lam r ≠ 0) (hw : ∀ j, A *ᵥ w j = 0)
    (z₀ : Fin q → Fin n → ℂ) (hXcol : ∀ j i, (X j).col i = (A ^ i.1) *ᵥ z₀ j)
    (hY : ∀ j, Y j = A * X j) :
    A.rank = R ∧ ∃ φ : Fin R → Fin q → ℂ,
      (let V : Matrix (Fin n) (Fin R) ℂ := Matrix.of fun i r ↦ v r i
      let S : Matrix (Fin m) (Fin R) ℂ := dmdTimeMatrix lam m
      let Φ : Matrix (Fin q) (Fin R) ℂ := Matrix.of fun j r ↦ φ r j
      tcaReconstruct V S Φ = stackFrontalSlices Y ∧
        tcaError (stackFrontalSlices Y) V S Φ = 0 ∧
        cpRank (stackFrontalSlices Y) ≤ R ∧
        IsOptimalTCADecomp (stackFrontalSlices Y) R V S Φ) := by
  obtain ⟨hrank, φ, hsub⟩ :=
    dmd_multiple_eq_sum_of_eigenbasis hRk hli hv hlam hw z₀ hXcol hY
  exact ⟨hrank, φ, lemma2_of_tcaReconstruct_eq (sub_eq_zero.mp hsub).symm⟩

/-- Linear-consistency specialization of `Matrix.lemma2_dmd_of_eigenbasis` with
`A = exactDMD (hcatSlices X) (hcatSlices Y)`. -/
theorem lemma2_dmd_of_isLinearlyConsistent_eigenbasis {n m q R k : ℕ}
    {X Y : Fin q → Matrix (Fin n) (Fin m) ℂ} {v : Fin R → Fin n → ℂ} {lam : Fin R → ℂ}
    {w : Fin k → Fin n → ℂ} (hlc : IsLinearlyConsistent (hcatSlices X) (hcatSlices Y))
    (hRk : R + k = n) (hli : LinearIndependent ℂ (Sum.elim v w))
    (hv : ∀ r, exactDMD (hcatSlices X) (hcatSlices Y) *ᵥ v r = lam r • v r)
    (hlam : ∀ r, lam r ≠ 0)
    (hw : ∀ j, exactDMD (hcatSlices X) (hcatSlices Y) *ᵥ w j = 0)
    (z₀ : Fin q → Fin n → ℂ)
    (hXcol : ∀ j i, (X j).col i = ((exactDMD (hcatSlices X) (hcatSlices Y)) ^ i.1) *ᵥ z₀ j) :
    (exactDMD (hcatSlices X) (hcatSlices Y)).rank = R ∧ ∃ φ : Fin R → Fin q → ℂ,
      (let V : Matrix (Fin n) (Fin R) ℂ := Matrix.of fun i r ↦ v r i
      let S : Matrix (Fin m) (Fin R) ℂ := dmdTimeMatrix lam m
      let Φ : Matrix (Fin q) (Fin R) ℂ := Matrix.of fun j r ↦ φ r j
      tcaReconstruct V S Φ = stackFrontalSlices Y ∧
        tcaError (stackFrontalSlices Y) V S Φ = 0 ∧
        cpRank (stackFrontalSlices Y) ≤ R ∧
        IsOptimalTCADecomp (stackFrontalSlices Y) R V S Φ) :=
  lemma2_dmd_of_eigenbasis hRk hli hv hlam hw z₀ hXcol
    fun j ↦ ((isLinearlyConsistent_hcatSlices_iff_exactDMD_mul_eq X Y).mp hlc j).symm

/-- **Exact DMD and `$R$-optimal` TCA comparison** (Eq. (16)): under
linearly consistent DMD modes `(v, lam, φ)`, both `(V, S, Φ)` and any `$R$-optimal` TCA
decomposition `(A', B', C')` reconstruct `stackFrontalSlices Y` with zero residual. -/
theorem general_tca_kmd_comp {n m q R : ℕ}
    {X Y : Fin q → Matrix (Fin n) (Fin m) ℂ} {v : Fin R → Fin n → ℂ} {lam : Fin R → ℂ}
    {φ : Fin R → Fin q → ℂ} {z₀ : Fin q → Fin n → ℂ}
    (hlc : IsLinearlyConsistent (hcatSlices X) (hcatSlices Y))
    (heig : ∀ r, exactDMD (hcatSlices X) (hcatSlices Y) *ᵥ v r = lam r • v r)
    (hz₀ : ∀ j, z₀ j = ∑ r : Fin R, φ r j • v r)
    (hXcol : ∀ j k, (X j).col k = (exactDMD (hcatSlices X) (hcatSlices Y) ^ k.1) *ᵥ z₀ j)
    {A' : Matrix (Fin n) (Fin R) ℂ} {B' : Matrix (Fin m) (Fin R) ℂ}
    {C' : Matrix (Fin q) (Fin R) ℂ}
    (hopt : IsOptimalTCADecomp (stackFrontalSlices Y) R A' B' C') :
    (let V : Matrix (Fin n) (Fin R) ℂ := Matrix.of fun i r ↦ v r i
    let S : Matrix (Fin m) (Fin R) ℂ := dmdTimeMatrix lam m
    let Φ : Matrix (Fin q) (Fin R) ℂ := Matrix.of fun j r ↦ φ r j
    stackFrontalSlices Y - tcaReconstruct V S Φ = 0 ∧
      stackFrontalSlices Y - tcaReconstruct A' B' C' = 0) := by
  intro V S Φ
  obtain ⟨hrec, -, hcp, -⟩ := lemma2_dmd_isOptimalTCADecomp hlc heig hz₀ hXcol
  exact ⟨sub_eq_zero.mpr hrec.symm,
    sub_eq_zero.mpr (lemma1_optimalTCADecomp_reconstruct hcp hopt).1.symm⟩

/-- **Repaired Lemma 3 (from `tcaReconstruct V S Φ = stackFrontalSlices Y`)**: whenever DMD modes
`(V, S, Φ)` reconstruct `stackFrontalSlices Y` and `2 * R + 2 ≤ Φ.kRank + V.kRank + S.kRank`,
`cpRank (stackFrontalSlices Y) = R` and every `R`-optimal TCA decomposition `(A', B', C')` agrees
with `(V, S, Φ)` up to column permutation and nonzero column scaling. -/
theorem lemma3_dmd_tca_exact_of_reconstruct_kRank {n m q R : ℕ}
    {Y : Fin q → Matrix (Fin n) (Fin m) ℂ}
    {V : Matrix (Fin n) (Fin R) ℂ} {S : Matrix (Fin m) (Fin R) ℂ}
    {Φ : Matrix (Fin q) (Fin R) ℂ}
    (hrec : tcaReconstruct V S Φ = stackFrontalSlices Y)
    (hkr : 2 * R + 2 ≤ Φ.kRank + V.kRank + S.kRank) :
    cpRank (stackFrontalSlices Y) = R ∧
      ∀ (A' : Matrix (Fin n) (Fin R) ℂ) (B' : Matrix (Fin m) (Fin R) ℂ)
        (C' : Matrix (Fin q) (Fin R) ℂ),
        IsOptimalTCADecomp (stackFrontalSlices Y) R A' B' C' →
        ∃ (π : Equiv.Perm (Fin R)) (α β γ : Fin R → ℂ),
          (∀ r, α r ≠ 0 ∧ β r ≠ 0 ∧ γ r ≠ 0) ∧
          (∀ r, α r * β r * γ r = 1) ∧
          (∀ r, A'.col (π r) = α r • V.col r) ∧
          (∀ r, B'.col (π r) = β r • S.col r) ∧
          (∀ r, C'.col (π r) = γ r • Φ.col r) :=
  tca_uniqueness_of_kRank hrec (by omega)

/-- **Repaired Lemma 3** (`CHAOS_revision_1.tex:253`, Eq. (17)): under linearly
consistent Exact DMD modes `(v, lam, φ)` with `2 * R + 2 ≤ Φ.kRank + V.kRank + S.kRank`, we have
`cpRank (stackFrontalSlices Y) = R` and every `R`-optimal TCA decomposition `(A', B', C')` of
`stackFrontalSlices Y` agrees with `(V, S, Φ)` up to column permutation `π : Equiv.Perm (Fin R)`
and nonzero column scalings `α r * β r * γ r = 1`. -/
theorem lemma3_dmd_tca_exact_of_kRank {n m q R : ℕ}
    {X Y : Fin q → Matrix (Fin n) (Fin m) ℂ} {v : Fin R → Fin n → ℂ} {lam : Fin R → ℂ}
    {φ : Fin R → Fin q → ℂ} {z₀ : Fin q → Fin n → ℂ}
    (hlc : IsLinearlyConsistent (hcatSlices X) (hcatSlices Y))
    (heig : ∀ r, exactDMD (hcatSlices X) (hcatSlices Y) *ᵥ v r = lam r • v r)
    (hz₀ : ∀ j, z₀ j = ∑ r : Fin R, φ r j • v r)
    (hXcol : ∀ j k, (X j).col k = (exactDMD (hcatSlices X) (hcatSlices Y) ^ k.1) *ᵥ z₀ j)
    (hkr : 2 * R + 2 ≤ (Matrix.of fun j r ↦ φ r j).kRank +
      (Matrix.of fun i r ↦ v r i).kRank + (dmdTimeMatrix lam m).kRank) :
    (let V : Matrix (Fin n) (Fin R) ℂ := Matrix.of fun i r ↦ v r i
    let S : Matrix (Fin m) (Fin R) ℂ := dmdTimeMatrix lam m
    let Φ : Matrix (Fin q) (Fin R) ℂ := Matrix.of fun j r ↦ φ r j
    cpRank (stackFrontalSlices Y) = R ∧
      ∀ (A' : Matrix (Fin n) (Fin R) ℂ) (B' : Matrix (Fin m) (Fin R) ℂ)
        (C' : Matrix (Fin q) (Fin R) ℂ),
        IsOptimalTCADecomp (stackFrontalSlices Y) R A' B' C' →
        ∃ (π : Equiv.Perm (Fin R)) (α β γ : Fin R → ℂ),
          (∀ r, α r ≠ 0 ∧ β r ≠ 0 ∧ γ r ≠ 0) ∧
          (∀ r, α r * β r * γ r = 1) ∧
          (∀ r, A'.col (π r) = α r • V.col r) ∧
          (∀ r, B'.col (π r) = β r • S.col r) ∧
          (∀ r, C'.col (π r) = γ r • Φ.col r)) :=
  lemma3_dmd_tca_exact_of_reconstruct_kRank
    (tcaReconstruct_dmd_eq_of_isLinearlyConsistent hlc heig hz₀ hXcol) hkr

/-- Repaired Lemma 3 stated with explicit `R = cpRank (stackFrontalSlices Y)` matching the
paper's phrasing (`CHAOS_revision_1.tex:253`). -/
theorem lemma3_dmd_tca_exact_of_cpRank_kRank {n m q R : ℕ}
    {X Y : Fin q → Matrix (Fin n) (Fin m) ℂ} {v : Fin R → Fin n → ℂ} {lam : Fin R → ℂ}
    {φ : Fin R → Fin q → ℂ} {z₀ : Fin q → Fin n → ℂ}
    (hlc : IsLinearlyConsistent (hcatSlices X) (hcatSlices Y))
    (heig : ∀ r, exactDMD (hcatSlices X) (hcatSlices Y) *ᵥ v r = lam r • v r)
    (hz₀ : ∀ j, z₀ j = ∑ r : Fin R, φ r j • v r)
    (hXcol : ∀ j k, (X j).col k = (exactDMD (hcatSlices X) (hcatSlices Y) ^ k.1) *ᵥ z₀ j)
    (hR : R = cpRank (stackFrontalSlices Y))
    (hkr : 2 * cpRank (stackFrontalSlices Y) + 2 ≤ (Matrix.of fun j r ↦ φ r j).kRank +
      (Matrix.of fun i r ↦ v r i).kRank + (dmdTimeMatrix lam m).kRank) :
    (let V : Matrix (Fin n) (Fin R) ℂ := Matrix.of fun i r ↦ v r i
    let S : Matrix (Fin m) (Fin R) ℂ := dmdTimeMatrix lam m
    let Φ : Matrix (Fin q) (Fin R) ℂ := Matrix.of fun j r ↦ φ r j
    ∀ (A' : Matrix (Fin n) (Fin R) ℂ) (B' : Matrix (Fin m) (Fin R) ℂ)
      (C' : Matrix (Fin q) (Fin R) ℂ),
      IsOptimalTCADecomp (stackFrontalSlices Y) R A' B' C' →
      ∃ (π : Equiv.Perm (Fin R)) (α β γ : Fin R → ℂ),
        (∀ r, α r ≠ 0 ∧ β r ≠ 0 ∧ γ r ≠ 0) ∧
        (∀ r, α r * β r * γ r = 1) ∧
        (∀ r, A'.col (π r) = α r • V.col r) ∧
        (∀ r, B'.col (π r) = β r • S.col r) ∧
        (∀ r, C'.col (π r) = γ r • Φ.col r)) :=
  (lemma3_dmd_tca_exact_of_kRank hlc heig hz₀ hXcol (hR ▸ hkr)).2

/-- **Exponential time-dependence corollary** (`CHAOS_revision_1.tex:257`): under the Kruskal-rank
hypotheses of repaired Lemma 3, the temporal modes of every `$R$-optimal` TCA decomposition
`(A', B', C')` are necessarily complex exponentials `B'.col (π r) t = β r * lam r ^ (t.1 + 1)`. -/
theorem tca_time_mode_exponential_of_kRank {n m q R : ℕ}
    {X Y : Fin q → Matrix (Fin n) (Fin m) ℂ} {v : Fin R → Fin n → ℂ} {lam : Fin R → ℂ}
    {φ : Fin R → Fin q → ℂ} {z₀ : Fin q → Fin n → ℂ}
    (hlc : IsLinearlyConsistent (hcatSlices X) (hcatSlices Y))
    (heig : ∀ r, exactDMD (hcatSlices X) (hcatSlices Y) *ᵥ v r = lam r • v r)
    (hz₀ : ∀ j, z₀ j = ∑ r : Fin R, φ r j • v r)
    (hXcol : ∀ j k, (X j).col k = (exactDMD (hcatSlices X) (hcatSlices Y) ^ k.1) *ᵥ z₀ j)
    (hkr : 2 * R + 2 ≤ (Matrix.of fun j r ↦ φ r j).kRank +
      (Matrix.of fun i r ↦ v r i).kRank + (dmdTimeMatrix lam m).kRank)
    {A' : Matrix (Fin n) (Fin R) ℂ} {B' : Matrix (Fin m) (Fin R) ℂ}
    {C' : Matrix (Fin q) (Fin R) ℂ}
    (hopt : IsOptimalTCADecomp (stackFrontalSlices Y) R A' B' C') :
    ∃ (π : Equiv.Perm (Fin R)) (β : Fin R → ℂ),
      (∀ r, β r ≠ 0) ∧ ∀ r (t : Fin m), B'.col (π r) t = β r * lam r ^ (t.1 + 1) := by
  obtain ⟨π, _, β, _, hnz, _, _, hB, _⟩ :=
    (lemma3_dmd_tca_exact_of_kRank hlc heig hz₀ hXcol hkr).2 A' B' C' hopt
  refine ⟨π, β, fun r ↦ (hnz r).2.1, fun r t ↦ ?_⟩
  rw [hB r, Pi.smul_apply, smul_eq_mul, dmdTimeMatrix_col]

private lemma not_equiv_perm_scale_id_col_add :
    let V : Matrix (Fin 3) (Fin 3) ℂ := 1
    let A' : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i r ↦
      if r = 0 then (if i = 2 then 0 else 1) else if r = 1 then (if i = 1 then 1 else 0)
      else (if i = 2 then 1 else 0)
    ¬ ∃ (π : Equiv.Perm (Fin 3)) (α : Fin 3 → ℂ), ∀ r, A'.col (π r) = α r • V.col r := by
  rintro V A' ⟨π, α, hA⟩
  have h0 := hA (π.symm 0)
  rw [π.apply_symm_apply] at h0
  have e0 := congrFun h0 0; have e1 := congrFun h0 1; have e2 := congrFun h0 2
  simp only [col_apply, Pi.smul_apply, smul_eq_mul, A', V, of_apply, Matrix.one_apply] at e0 e1 e2
  have hs : π.symm 0 = 0 ∨ π.symm 0 = 1 ∨ π.symm 0 = 2 := by omega
  rcases hs with h | h | h <;> rw [h] at e0 e1 e2 <;> simp_all

private lemma modeUnfold_zero_tcaReconstruct {n m q R : ℕ} {𝕜 : Type*} [CommSemiring 𝕜]
    (A : Matrix (Fin n) (Fin R) 𝕜) (B : Matrix (Fin m) (Fin R) 𝕜)
    (C : Matrix (Fin q) (Fin R) 𝕜) (i : Fin (![n, m, q] 0))
    (rest : (d : {d : Fin 3 // d ≠ 0}) → Fin (![n, m, q] d.1)) :
    modeUnfold (0 : Fin 3) (tcaReconstruct A B C) i rest =
      ∑ r : Fin R, A i r * B (rest ⟨1, by decide⟩) r * C (rest ⟨2, by decide⟩) r := by
  rw [modeUnfold_apply, tcaReconstruct_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have h1 : ¬ (1 : Fin 3) = 0 := by decide
  have h2 : ¬ (2 : Fin 3) = 0 := by decide
  simp only [↓reduceDIte, eq_false h1, eq_false h2]

private lemma mul_pinv_eq_one_of_rank_eq {n : ℕ} {κ : Type*} [Fintype κ]
    {X : Matrix (Fin n) κ ℂ} (hrank : X.rank = n) : X * X.pinv = 1 := by
  classical
  have hdet : IsUnit (X * Xᴴ).det :=
    (isUnit_iff_isUnit_det _).mp
      ((isUnit_self_mul_conjTranspose_iff_rank_eq_card X).mpr (by simpa using hrank))
  calc X * X.pinv
      = (X * X.pinv) * ((X * Xᴴ) * (X * Xᴴ)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = ((X * X.pinv * X) * Xᴴ) * (X * Xᴴ)⁻¹ := by simp only [Matrix.mul_assoc]
    _ = (X * Xᴴ) * (X * Xᴴ)⁻¹ := by rw [mul_pinv_mul_self]
    _ = 1 := Matrix.mul_nonsing_inv _ hdet

private lemma rank_eq_of_linearIndependent_cols {m : ℕ} {n : Type*} [Fintype n]
    {𝕜 : Type*} [Field 𝕜] (M : Matrix (Fin m) n 𝕜) (cols : Fin m → n)
    (hli : LinearIndependent 𝕜 (fun j ↦ M.col (cols j))) : M.rank = m := by
  refine le_antisymm (M.rank_le_card_height.trans_eq (Fintype.card_fin m)) ?_
  rw [Matrix.rank_eq_finrank_span_cols]
  have hsub : Submodule.span 𝕜 (Set.range fun j ↦ M.col (cols j)) ≤
      Submodule.span 𝕜 (Set.range M.col) :=
    Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨cols j, rfl⟩)
  have hfin := finrank_span_eq_card hli
  rw [Fintype.card_fin] at hfin
  have : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range M.col)) :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)
  exact hfin.symm.trans_le (Submodule.finrank_mono hsub)

private lemma cpRank_sharpness_dmd_eq_three
    {V S : Matrix (Fin 3) (Fin 3) ℂ} {Φ : Matrix (Fin 2) (Fin 3) ℂ}
    (hV : V = 1) (hS : S = dmdTimeMatrix (![1, 2, 3] : Fin 3 → ℂ) 3)
    (hΦ : Φ = Matrix.of fun j r ↦
      if r = 2 then (if j = 1 then 1 else 0) else (if j = 0 then 1 else 0)) :
    cpRank (tcaReconstruct V S Φ) = 3 := by
  subst hV hS hΦ
  refine le_antisymm (cpRank_tcaReconstruct_le _ _ _) ?_
  let mkRest (t : Fin 3) (j : Fin 2) :
      (d : {d : Fin 3 // d ≠ 0}) → Fin (![3, 3, 2] d.1) := fun ⟨d, hd⟩ ↦
    match d, hd with
    | ⟨0, _⟩, hd => absurd rfl hd
    | ⟨1, _⟩, _ => t
    | ⟨2, _⟩, _ => j
  let rcols : Fin 3 → (d : {d : Fin 3 // d ≠ 0}) → Fin (![3, 3, 2] d.1) :=
    fun k ↦ if k = 0 then mkRest 0 0 else if k = 1 then mkRest 1 0 else mkRest 0 1
  let T : ((k : Fin 3) → Fin (![3, 3, 2] k)) → ℂ :=
    tcaReconstruct (1 : Matrix (Fin 3) (Fin 3) ℂ) (dmdTimeMatrix (![1, 2, 3] : Fin 3 → ℂ) 3)
      (Matrix.of fun (j : Fin 2) (r : Fin 3) ↦
        if r = 2 then (if j = 1 then 1 else 0) else (if j = 0 then 1 else 0))
  have hentry : ∀ (k : Fin 3) (i : Fin (![3, 3, 2] 0)),
      (modeUnfold (0 : Fin 3) T).col (rcols k) i =
        if k = 0 then (if i.1 = 0 then 1 else if i.1 = 1 then 2 else 0)
        else if k = 1 then (if i.1 = 0 then 1 else if i.1 = 1 then 4 else 0)
        else (if i.1 = 2 then 3 else 0) := fun k i ↦ by
    rw [col_apply, modeUnfold_zero_tcaReconstruct, Fin.sum_univ_three]
    have hone : ∀ (x : Fin (![3, 3, 2] 0)) (r : Fin 3),
        (1 : Matrix (Fin 3) (Fin 3) ℂ) x r = if x.1 = r.1 then 1 else 0 := fun x r ↦ by
      change (1 : Matrix (Fin 3) (Fin 3) ℂ) ⟨x.1, x.isLt⟩ r = _
      simp [Matrix.one_apply, Fin.ext_iff]
    have hi0 : (i : ℕ) < 3 := i.isLt
    have hi : (i : ℕ) = 0 ∨ (i : ℕ) = 1 ∨ (i : ℕ) = 2 := by omega
    have hk0 : (k : ℕ) = 0 ∨ (k : ℕ) = 1 ∨ (k : ℕ) = 2 := by omega
    rcases hk0 with hk | hk | hk <;> rcases hi with h0 | h0 | h0
    all_goals
      rw [show k = ⟨_, by decide⟩ from Fin.ext hk, show i = ⟨_, by decide⟩ from Fin.ext h0]
      simp [rcols, mkRest, dmdTimeMatrix_apply, hone, show (2 : ℂ) ^ 2 = 4 by norm_num]
  have hli : LinearIndependent ℂ (fun k ↦ (modeUnfold (0 : Fin 3) T).col (rcols k)) := by
    rw [Fintype.linearIndependent_iff]; intro g hg
    have e0 := congrFun hg ⟨0, by decide⟩
    have e1 := congrFun hg ⟨1, by decide⟩
    have e2 := congrFun hg ⟨2, by decide⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fin.sum_univ_three, hentry] at e0 e1 e2
    norm_num at e0 e1 e2
    have hg2 : g 2 = 0 := e2
    have h2 : g 1 * 2 = 0 := by linear_combination e1 - 2 * e0
    have hg1 : g 1 = 0 := (mul_eq_zero.mp h2).resolve_right (by norm_num)
    have hg0 : g 0 = 0 := by rw [hg1, add_zero] at e0; exact e0
    intro k; fin_cases k <;> [exact hg0; exact hg1; exact hg2]
  have hunf : (modeUnfold (0 : Fin 3) T).rank = 3 :=
    rank_eq_of_linearIndependent_cols (modeUnfold (0 : Fin 3) T) rcols hli
  exact hunf.symm.trans_le (rank_modeUnfold_le_cpRank 0 T)

/-- **Sharpness counterexample for ordinary matrix rank in Lemma 3** (`CHAOS_revision_1.tex:253`):
there exist linearly consistent 3-step trajectories `X, Y : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ` with
full-eigenbasis Exact DMD operator `A = diagonal ![1, 2, 3]` of rank `R = 3 = cpRank Y_ten` and
factor ranks `Φ.rank + V.rank + S.rank = 2 + 3 + 3 = 8 ≥ 2 * 3 + 2`, yet admitting a `3`-optimal
TCA decomposition `(A', B', C')` not equivalent to `(V, S, Φ)` up to permutation and scaling. -/
theorem exists_dmd_tca_not_unique_of_rank_bound :
    ∃ (X Y : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ) (v : Fin 3 → Fin 3 → ℂ) (lam : Fin 3 → ℂ)
      (φ : Fin 3 → Fin 2 → ℂ) (z₀ : Fin 2 → Fin 3 → ℂ),
      let V : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i r ↦ v r i
      let S : Matrix (Fin 3) (Fin 3) ℂ := dmdTimeMatrix lam 3
      let Φ : Matrix (Fin 2) (Fin 3) ℂ := Matrix.of fun j r ↦ φ r j
      IsLinearlyConsistent (hcatSlices X) (hcatSlices Y) ∧
      (∀ r, exactDMD (hcatSlices X) (hcatSlices Y) *ᵥ v r = lam r • v r) ∧
      (∀ j, z₀ j = ∑ r : Fin 3, φ r j • v r) ∧
      (∀ j k, (X j).col k = (exactDMD (hcatSlices X) (hcatSlices Y) ^ k.1) *ᵥ z₀ j) ∧
      cpRank (stackFrontalSlices Y) = 3 ∧
      2 * cpRank (stackFrontalSlices Y) + 2 ≤ Φ.rank + V.rank + S.rank ∧
      ∃ (A' : Matrix (Fin 3) (Fin 3) ℂ) (B' : Matrix (Fin 3) (Fin 3) ℂ)
        (C' : Matrix (Fin 2) (Fin 3) ℂ),
        IsOptimalTCADecomp (stackFrontalSlices Y) 3 A' B' C' ∧
        ¬ ∃ (π : Equiv.Perm (Fin 3)) (α β γ : Fin 3 → ℂ),
          (∀ r, α r * β r * γ r = 1) ∧
          (∀ r, A'.col (π r) = α r • V.col r) ∧
          (∀ r, B'.col (π r) = β r • S.col r) ∧
          (∀ r, C'.col (π r) = γ r • Φ.col r) := by
  let v : Fin 3 → Fin 3 → ℂ := fun r i ↦ if i = r then 1 else 0
  let lam : Fin 3 → ℂ := ![1, 2, 3]
  let φ : Fin 3 → Fin 2 → ℂ := fun r j ↦
    if r = 2 then (if j = 1 then 1 else 0) else (if j = 0 then 1 else 0)
  let Aop : Matrix (Fin 3) (Fin 3) ℂ := diagonal lam
  let z₀ : Fin 2 → Fin 3 → ℂ := fun j ↦ ∑ r : Fin 3, φ r j • v r
  let X : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ := fun j ↦ Matrix.of fun i k ↦ ((Aop ^ k.1) *ᵥ z₀ j) i
  let Y : Fin 2 → Matrix (Fin 3) (Fin 3) ℂ := fun j ↦ Aop * X j
  have hV_eq : (Matrix.of fun i r ↦ v r i) = (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    ext i r; simp [v, Matrix.one_apply]
  have hX_full : (hcatSlices X).rank = 3 := by
    let cols : Fin 3 → Fin 2 × Fin 3 := ![(0, 0), (0, 1), (1, 0)]
    refine rank_eq_of_linearIndependent_cols (hcatSlices X) cols ?_
    rw [Fintype.linearIndependent_iff]; intro g hg
    have hcols : ∀ (k i : Fin 3), (hcatSlices X).col (cols k) i =
        if k = 0 then (if i = 2 then 0 else 1)
        else if k = 1 then (if i = 0 then 1 else if i = 1 then 2 else 0)
        else (if i = 2 then 1 else 0) := fun k i ↦ by
      fin_cases k <;> fin_cases i <;>
        simp [cols, X, Aop, z₀, φ, v, lam, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    have e0 := congrFun hg 0; have e1 := congrFun hg 1; have e2 := congrFun hg 2
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Fin.sum_univ_three, hcols] at e0 e1 e2
    norm_num at e0 e1 e2
    have hg1 : g 1 = 0 := by linear_combination e1 - e0
    have hg0 : g 0 = 0 := by rw [hg1, add_zero] at e0; exact e0
    intro k; fin_cases k <;> [exact hg0; exact hg1; exact e2]
  have hexact : exactDMD (hcatSlices X) (hcatSlices Y) = Aop := by
    have hYcat : hcatSlices Y = Aop * hcatSlices X := by rw [mul_hcatSlices]
    rw [exactDMD_def, hYcat, Matrix.mul_assoc, mul_pinv_eq_one_of_rank_eq hX_full, Matrix.mul_one]
  have hlc : IsLinearlyConsistent (hcatSlices X) (hcatSlices Y) :=
    isLinearlyConsistent_of_eq_mul (by rw [mul_hcatSlices])
  have heig : ∀ r, exactDMD (hcatSlices X) (hcatSlices Y) *ᵥ v r = lam r • v r := fun r ↦ by
    rw [hexact]; ext i; fin_cases r <;> fin_cases i <;>
      simp [Aop, v, lam, Matrix.mulVec, dotProduct]
  have hXcol : ∀ j k, (X j).col k =
      (exactDMD (hcatSlices X) (hcatSlices Y) ^ k.1) *ᵥ z₀ j := fun j k ↦ by
    rw [hexact]; rfl
  let V : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i r ↦ v r i
  let S : Matrix (Fin 3) (Fin 3) ℂ := dmdTimeMatrix lam 3
  let Φ : Matrix (Fin 2) (Fin 3) ℂ := Matrix.of fun j r ↦ φ r j
  have hrec : tcaReconstruct V S Φ = stackFrontalSlices Y :=
    tcaReconstruct_dmd_eq_of_isLinearlyConsistent hlc heig (fun _ ↦ rfl) hXcol
  have hcp : cpRank (stackFrontalSlices Y) = 3 :=
    hrec ▸ cpRank_sharpness_dmd_eq_three hV_eq rfl rfl
  have hVr : V.rank = 3 := by change (Matrix.of fun i r ↦ v r i).rank = 3; rw [hV_eq]; simp
  have hSr : S.rank = 3 := by
    have hinj : Function.Injective lam := fun r₁ r₂ h ↦ by
      fin_cases r₁ <;> fin_cases r₂ <;> first | rfl | (simp [lam] at h)
    have hnz : ∀ r, lam r ≠ 0 := fun r ↦ by fin_cases r <;> norm_num [lam]
    have hSk : S.kRank = 3 := by
      change (dmdTimeMatrix lam 3).kRank = 3
      rw [dmdTimeMatrix_def]; exact kRank_vandermonde_pow (m := 3) (R := 3) le_rfl hinj hnz
    exact le_antisymm (S.rank_le_card_height.trans_eq (Fintype.card_fin 3))
      (hSk.symm.trans_le S.kRank_le_rank)
  have hΦr : Φ.rank = 2 := by
    refine rank_eq_of_linearIndependent_cols Φ ![0, 2] ?_
    rw [Fintype.linearIndependent_iff]; intro g hg
    have e0 := congrFun hg 0; have e1 := congrFun hg 1
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul, col_apply,
      Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Φ, of_apply, φ] at e0 e1
    norm_num at e0 e1; intro k; fin_cases k <;> simp [e0, e1]
  let A' : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun i r ↦
    if r = 0 then (if i = 2 then 0 else 1) else if r = 1 then (if i = 1 then 1 else 0)
    else (if i = 2 then 1 else 0)
  let B' : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun t r ↦
    if r = 0 then S t 0 else if r = 1 then S t 1 - S t 0 else S t 2
  let C' : Matrix (Fin 2) (Fin 3) ℂ := Φ
  have hrec' : tcaReconstruct A' B' C' = stackFrontalSlices Y := by
    rw [← stackFrontalSlices_frontalSlice (tcaReconstruct A' B' C'), ← hrec,
      ← stackFrontalSlices_frontalSlice (tcaReconstruct V S Φ)]
    congr 1; funext j; ext i t
    rw [frontalSlice_tcaReconstruct, frontalSlice_tcaReconstruct, Fin.sum_univ_three,
      Fin.sum_univ_three]
    fin_cases i <;> fin_cases j <;> simp [A', B', C', V, Φ, v, φ]
  have hrank_sum : 2 * cpRank (stackFrontalSlices Y) + 2 ≤ Φ.rank + V.rank + S.rank := by
    rw [hcp, hΦr, hVr, hSr]
  refine ⟨X, Y, v, lam, φ, z₀, hlc, heig, fun _ ↦ rfl, hXcol, hcp, hrank_sum,
    A', B', C', isOptimalTCADecomp_of_tcaReconstruct_eq hrec', ?_⟩
  rintro ⟨π, α, _, _, _, hA, _, _⟩
  exact not_equiv_perm_scale_id_col_add ⟨π, α, fun r ↦ by
    have hr := hA r
    change A'.col (π r) = α r • (Matrix.of fun i r ↦ v r i).col r at hr
    rw [hV_eq] at hr
    exact hr⟩

/-- **Sharpness counterexample for ordinary rank in Eq. (15)**
(`CHAOS_revision_1.tex:219`): there exists a `3 × 3 × 2` complex tensor `Y` of CP rank `3`
admitting an exact decomposition `tcaReconstruct V S Φ = Y` with
`V.rank + S.rank + Φ.rank = 3 + 3 + 2 = 8 ≥ 2 * cpRank Y + 2`, yet admitting a second
`3`-optimal decomposition not equivalent to `(V, S, Φ)` up to permutation and scaling. -/
theorem exists_tca_not_unique_of_rank_bound :
    ∃ (Y : ((k : Fin 3) → Fin (![3, 3, 2] k)) → ℂ)
      (V : Matrix (Fin 3) (Fin 3) ℂ) (S : Matrix (Fin 3) (Fin 3) ℂ)
      (Φ : Matrix (Fin 2) (Fin 3) ℂ)
      (A' : Matrix (Fin 3) (Fin 3) ℂ) (B' : Matrix (Fin 3) (Fin 3) ℂ)
      (C' : Matrix (Fin 2) (Fin 3) ℂ),
      tcaReconstruct V S Φ = Y ∧ cpRank Y = 3 ∧
      2 * cpRank Y + 2 ≤ V.rank + S.rank + Φ.rank ∧
      IsOptimalTCADecomp Y 3 A' B' C' ∧
      ¬ ∃ (π : Equiv.Perm (Fin 3)) (α β γ : Fin 3 → ℂ),
        (∀ r, α r * β r * γ r = 1) ∧
        (∀ r, A'.col (π r) = α r • V.col r) ∧
        (∀ r, B'.col (π r) = β r • S.col r) ∧
        (∀ r, C'.col (π r) = γ r • Φ.col r) := by
  obtain ⟨_, Y, v, lam, φ, _, hlc, heig, hz₀, hXcol, hcp, _, A', B', C', hopt, hnot⟩ :=
    exists_dmd_tca_not_unique_of_rank_bound
  exact ⟨stackFrontalSlices Y, _, _, _, A', B', C',
    tcaReconstruct_dmd_eq_of_isLinearlyConsistent hlc heig hz₀ hXcol, hcp, by omega, hopt, hnot⟩

end CorrespondenceSectionIV

/-! ### 3. Synthetic dynamical system and concrete Section V witness -/

section SyntheticSystem

/-- Synthetic complex eigenvalue `exp (2π i (α / 10) + β / 10)` from Section V
(`CHAOS_revision_1.tex:267`). -/
noncomputable def syntheticEigval (α β : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (α / 10) + (β / 10))

/-- Definitional expansion of `Matrix.syntheticEigval`. -/
theorem syntheticEigval_def (α β : ℝ) :
    syntheticEigval α β = Complex.exp (2 * Real.pi * Complex.I * (α / 10) + (β / 10)) := rfl

/-- Every synthetic eigenvalue `Matrix.syntheticEigval α β` is nonzero. -/
theorem syntheticEigval_ne_zero (α β : ℝ) : syntheticEigval α β ≠ 0 :=
  Complex.exp_ne_zero _

/-- Modulus of `Matrix.syntheticEigval α β`: `‖syntheticEigval α β‖ = Real.exp (β / 10)`. -/
@[simp, grind =]
theorem norm_syntheticEigval (α β : ℝ) : ‖syntheticEigval α β‖ = Real.exp (β / 10) := by
  rw [syntheticEigval_def, Complex.norm_exp]
  have hre : (2 * (Real.pi : ℂ) * Complex.I * ((α : ℂ) / 10) + (β : ℂ) / 10).re = β / 10 := by
    have hmul : (2 : ℂ) * (Real.pi : ℂ) * Complex.I * ((α : ℂ) / 10) =
        ((2 * Real.pi * (α / 10) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hmul, Complex.add_re]
    simp
  simp [hre]

/-- Distinct growth/decay parameters `β₀ ≠ β₁` yield distinct eigenvalues
`syntheticEigval α₀ β₀ ≠ syntheticEigval α₁ β₁`. -/
theorem syntheticEigval_ne_of_ne {α₀ β₀ α₁ β₁ : ℝ} (hβ : β₀ ≠ β₁) :
    syntheticEigval α₀ β₀ ≠ syntheticEigval α₁ β₁ := by
  intro h
  have hn := congrArg norm h
  rw [norm_syntheticEigval, norm_syntheticEigval] at hn
  exact hβ (by linarith [Real.exp_injective hn])

/-- The `N × R` synthetic time matrix `S` with entries `S t r = lam r ^ (t.1 + 1)`. -/
def syntheticTimeMatrix {R : ℕ} (lam : Fin R → ℂ) (N : ℕ) : Matrix (Fin N) (Fin R) ℂ :=
  dmdTimeMatrix lam N

/-- Definitional expansion of `Matrix.syntheticTimeMatrix`. -/
theorem syntheticTimeMatrix_def {R : ℕ} (lam : Fin R → ℂ) (N : ℕ) :
    syntheticTimeMatrix lam N = dmdTimeMatrix lam N := rfl

/-- Entrywise evaluation of `Matrix.syntheticTimeMatrix`. -/
@[simp, grind =]
theorem syntheticTimeMatrix_apply {R : ℕ} (lam : Fin R → ℂ) (N : ℕ) (t : Fin N) (r : Fin R) :
    syntheticTimeMatrix lam N t r = lam r ^ (t.1 + 1) := rfl

/-- The `N × R` shifted synthetic time matrix `S'` with entries `S' t r = lam r ^ (t.1 + 2)`. -/
def syntheticShiftTimeMatrix {R : ℕ} (lam : Fin R → ℂ) (N : ℕ) : Matrix (Fin N) (Fin R) ℂ :=
  Matrix.of fun t r ↦ lam r ^ (t.1 + 2)

/-- Definitional expansion of `Matrix.syntheticShiftTimeMatrix`. -/
theorem syntheticShiftTimeMatrix_def {R : ℕ} (lam : Fin R → ℂ) (N : ℕ) :
    syntheticShiftTimeMatrix lam N = Matrix.of fun t r ↦ lam r ^ (t.1 + 2) := rfl

/-- Entrywise evaluation of `Matrix.syntheticShiftTimeMatrix`. -/
@[simp, grind =]
theorem syntheticShiftTimeMatrix_apply {R : ℕ} (lam : Fin R → ℂ) (N : ℕ) (t : Fin N) (r : Fin R) :
    syntheticShiftTimeMatrix lam N t r = lam r ^ (t.1 + 2) := rfl

/-- Relationship `syntheticShiftTimeMatrix lam N = syntheticTimeMatrix lam N * diagonal lam`. -/
theorem syntheticShiftTimeMatrix_eq_mul_diagonal {R : ℕ} (lam : Fin R → ℂ) (N : ℕ) :
    syntheticShiftTimeMatrix lam N = syntheticTimeMatrix lam N * diagonal lam := by
  ext t r
  rw [syntheticShiftTimeMatrix_apply, Matrix.mul_diagonal, syntheticTimeMatrix_apply, pow_succ]

/-- The `q × R` synthetic initial-condition amplitude matrix `Φ` with entries
`(((xInit j) ^ (γ r) : ℝ) : ℂ)`. -/
noncomputable def syntheticInitMatrix {q R : ℕ} (xInit : Fin q → ℝ) (γ : Fin R → ℝ) :
    Matrix (Fin q) (Fin R) ℂ :=
  Matrix.of fun j r ↦ (((xInit j) ^ (γ r) : ℝ) : ℂ)

/-- Definitional expansion of `Matrix.syntheticInitMatrix`. -/
theorem syntheticInitMatrix_def {q R : ℕ} (xInit : Fin q → ℝ) (γ : Fin R → ℝ) :
    syntheticInitMatrix xInit γ = Matrix.of fun j r ↦ (((xInit j) ^ (γ r) : ℝ) : ℂ) := rfl

/-- Entrywise evaluation of `Matrix.syntheticInitMatrix`. -/
@[simp, grind =]
theorem syntheticInitMatrix_apply {q R : ℕ} (xInit : Fin q → ℝ) (γ : Fin R → ℝ)
    (j : Fin q) (r : Fin R) :
    syntheticInitMatrix xInit γ j r = (((xInit j) ^ (γ r) : ℝ) : ℂ) := rfl

/-- The synthetic state data tensor `X = tcaReconstruct V (syntheticTimeMatrix lam N) Φ`
(`CHAOS_revision_1.tex:272`). -/
noncomputable def syntheticTensorX {n q R : ℕ} (v : Fin R → Fin n → ℂ) (lam : Fin R → ℂ)
    (N : ℕ) (xInit : Fin q → ℝ) (γ : Fin R → ℝ) :
    ((k : Fin 3) → Fin (![n, N, q] k)) → ℂ :=
  tcaReconstruct (Matrix.of fun i r ↦ v r i) (syntheticTimeMatrix lam N)
    (syntheticInitMatrix xInit γ)

/-- Definitional expansion of `Matrix.syntheticTensorX`. -/
theorem syntheticTensorX_def {n q R : ℕ} (v : Fin R → Fin n → ℂ) (lam : Fin R → ℂ)
    (N : ℕ) (xInit : Fin q → ℝ) (γ : Fin R → ℝ) :
    syntheticTensorX v lam N xInit γ =
      tcaReconstruct (Matrix.of fun i r ↦ v r i) (syntheticTimeMatrix lam N)
        (syntheticInitMatrix xInit γ) := rfl

/-- Entrywise evaluation of `Matrix.syntheticTensorX`. -/
@[simp, grind =]
theorem syntheticTensorX_apply {n q R : ℕ} (v : Fin R → Fin n → ℂ) (lam : Fin R → ℂ)
    (N : ℕ) (xInit : Fin q → ℝ) (γ : Fin R → ℝ) (θ : (k : Fin 3) → Fin (![n, N, q] k)) :
    syntheticTensorX v lam N xInit γ θ =
      ∑ r : Fin R, v r (θ 0) * lam r ^ ((θ 1).1 + 1) * (((xInit (θ 2)) ^ (γ r) : ℝ) : ℂ) := by
  rw [syntheticTensorX_def, tcaReconstruct_apply]
  rfl

/-- The synthetic shifted data tensor `Y = tcaReconstruct V (syntheticShiftTimeMatrix lam N) Φ`
(`CHAOS_revision_1.tex:273`). -/
noncomputable def syntheticTensorY {n q R : ℕ} (v : Fin R → Fin n → ℂ) (lam : Fin R → ℂ)
    (N : ℕ) (xInit : Fin q → ℝ) (γ : Fin R → ℝ) :
    ((k : Fin 3) → Fin (![n, N, q] k)) → ℂ :=
  tcaReconstruct (Matrix.of fun i r ↦ v r i) (syntheticShiftTimeMatrix lam N)
    (syntheticInitMatrix xInit γ)

/-- Definitional expansion of `Matrix.syntheticTensorY`. -/
theorem syntheticTensorY_def {n q R : ℕ} (v : Fin R → Fin n → ℂ) (lam : Fin R → ℂ)
    (N : ℕ) (xInit : Fin q → ℝ) (γ : Fin R → ℝ) :
    syntheticTensorY v lam N xInit γ =
      tcaReconstruct (Matrix.of fun i r ↦ v r i) (syntheticShiftTimeMatrix lam N)
        (syntheticInitMatrix xInit γ) := rfl

/-- Entrywise evaluation of `Matrix.syntheticTensorY`. -/
@[simp, grind =]
theorem syntheticTensorY_apply {n q R : ℕ} (v : Fin R → Fin n → ℂ) (lam : Fin R → ℂ)
    (N : ℕ) (xInit : Fin q → ℝ) (γ : Fin R → ℝ) (θ : (k : Fin 3) → Fin (![n, N, q] k)) :
    syntheticTensorY v lam N xInit γ θ =
      ∑ r : Fin R, v r (θ 0) * lam r ^ ((θ 1).1 + 2) * (((xInit (θ 2)) ^ (γ r) : ℝ) : ℂ) := by
  rw [syntheticTensorY_def, tcaReconstruct_apply]
  rfl

/-- The synthetic linear dynamical operator `∑ r, lam r • vecMulVec (v r) (star (v r))`. -/
def syntheticOperator {n R : ℕ} (v : Fin R → Fin n → ℂ) (lam : Fin R → ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  ∑ r : Fin R, lam r • Matrix.vecMulVec (v r) (star (v r))

/-- Definitional expansion of `Matrix.syntheticOperator`. -/
theorem syntheticOperator_def {n R : ℕ} (v : Fin R → Fin n → ℂ) (lam : Fin R → ℂ) :
    syntheticOperator v lam = ∑ r : Fin R, lam r • Matrix.vecMulVec (v r) (star (v r)) := rfl

/-- Factorized form `syntheticOperator v lam = V * diagonal lam * Vᴴ` for `V = [v_0 | ⋯]`. -/
theorem syntheticOperator_eq_mul_diagonal_mul_conjTranspose {n R : ℕ}
    (v : Fin R → Fin n → ℂ) (lam : Fin R → ℂ) :
    syntheticOperator v lam =
      (Matrix.of fun i r ↦ v r i) * diagonal lam * (Matrix.of fun i r ↦ v r i)ᴴ := by
  ext i k
  rw [syntheticOperator_def, Matrix.mul_apply]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, Pi.star_apply,
    Matrix.mul_diagonal, Matrix.conjTranspose_apply, of_apply]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

/-- Each orthonormal mode vector `v r` is an eigenvector of `syntheticOperator v lam` with
eigenvalue `lam r`. -/
theorem syntheticOperator_mulVec_of_orthonormal {n R : ℕ} {v : Fin R → Fin n → ℂ}
    (hV : (Matrix.of fun i r ↦ v r i)ᴴ * (Matrix.of fun i r ↦ v r i) = 1)
    (lam : Fin R → ℂ) (r : Fin R) :
    syntheticOperator v lam *ᵥ v r = lam r • v r := by
  let V : Matrix (Fin n) (Fin R) ℂ := Matrix.of fun i s ↦ v s i
  have hmul : syntheticOperator v lam * V = V * diagonal lam := by
    rw [syntheticOperator_eq_mul_diagonal_mul_conjTranspose, Matrix.mul_assoc, hV, Matrix.mul_one]
  ext i
  have hi := congrFun (congrFun hmul i) r
  rw [Matrix.mul_apply, Matrix.mul_diagonal] at hi
  simpa [V, Matrix.mulVec, dotProduct] using hi.trans (mul_comm _ _)

/-- When `Vᴴ * V = 1` and every `lam r ≠ 0`, `syntheticOperator v lam` has rank `R`. -/
theorem rank_syntheticOperator_eq {n R : ℕ} {v : Fin R → Fin n → ℂ} {lam : Fin R → ℂ}
    (hV : (Matrix.of fun i r ↦ v r i)ᴴ * (Matrix.of fun i r ↦ v r i) = 1)
    (hlam : ∀ r, lam r ≠ 0) :
    (syntheticOperator v lam).rank = R := by
  let V : Matrix (Fin n) (Fin R) ℂ := Matrix.of fun i s ↦ v s i
  let D : Matrix (Fin R) (Fin R) ℂ := diagonal lam
  let Dinv : Matrix (Fin R) (Fin R) ℂ := diagonal fun r ↦ (lam r)⁻¹
  have hDDinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext r; exact mul_inv_cancel₀ (hlam r)
  rw [syntheticOperator_eq_mul_diagonal_mul_conjTranspose]
  have hle : (V * D * Vᴴ).rank ≤ R :=
    (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans
      (D.rank_le_card_height.trans_eq (Fintype.card_fin R)))
  have hrec : Vᴴ * (V * D * Vᴴ) * V * Dinv = 1 := by
    calc Vᴴ * (V * D * Vᴴ) * V * Dinv
        = (Vᴴ * V) * D * (Vᴴ * V) * Dinv := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hV, Matrix.one_mul, Matrix.mul_one, hDDinv]
  have hge : R ≤ (V * D * Vᴴ).rank := by
    calc R = (1 : Matrix (Fin R) (Fin R) ℂ).rank := by rw [Matrix.rank_one, Fintype.card_fin]
      _ = (Vᴴ * (V * D * Vᴴ) * V * Dinv).rank := by rw [hrec]
      _ ≤ (Vᴴ * (V * D * Vᴴ) * V).rank := rank_mul_le_left _ _
      _ ≤ (Vᴴ * (V * D * Vᴴ)).rank := rank_mul_le_left _ _
      _ ≤ (V * D * Vᴴ).rank := rank_mul_le_right _ _
  exact le_antisymm hle hge

/-- When `Vᴴ * V = 1`, `syntheticOperator v lam` maps every frontal slice of `syntheticTensorX`
to the corresponding frontal slice of `syntheticTensorY`. -/
theorem syntheticOperator_mul_frontalSlice {n N q R : ℕ} {v : Fin R → Fin n → ℂ}
    (hV : (Matrix.of fun i r ↦ v r i)ᴴ * (Matrix.of fun i r ↦ v r i) = 1)
    (lam : Fin R → ℂ) (xInit : Fin q → ℝ) (γ : Fin R → ℝ) (j : Fin q) :
    syntheticOperator v lam * frontalSlice (syntheticTensorX v lam N xInit γ) j =
      frontalSlice (syntheticTensorY v lam N xInit γ) j := by
  let V : Matrix (Fin n) (Fin R) ℂ := Matrix.of fun i r ↦ v r i
  let Φ : Matrix (Fin q) (Fin R) ℂ := syntheticInitMatrix xInit γ
  have hX : frontalSlice (syntheticTensorX v lam N xInit γ) j =
      V * diagonal (fun r ↦ Φ j r) * (syntheticTimeMatrix lam N)ᵀ := by
    ext i t
    rw [syntheticTensorX_def, frontalSlice_tcaReconstruct, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, syntheticTimeMatrix_apply, V, Φ]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hY : frontalSlice (syntheticTensorY v lam N xInit γ) j =
      V * diagonal lam * diagonal (fun r ↦ Φ j r) * (syntheticTimeMatrix lam N)ᵀ := by
    ext i t
    rw [syntheticTensorY_def, frontalSlice_tcaReconstruct, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.transpose_apply, syntheticTimeMatrix_apply,
      syntheticShiftTimeMatrix_apply, V, Φ]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [show t.1 + 2 = (t.1 + 1) + 1 from rfl, pow_succ]; ring
  rw [hX, hY, syntheticOperator_eq_mul_diagonal_mul_conjTranspose]
  calc (V * diagonal lam * Vᴴ) * (V * diagonal (fun r ↦ Φ j r) * (syntheticTimeMatrix lam N)ᵀ)
      = V * diagonal lam * (Vᴴ * V) * diagonal (fun r ↦ Φ j r) *
          (syntheticTimeMatrix lam N)ᵀ := by simp only [Matrix.mul_assoc]
    _ = V * diagonal lam * diagonal (fun r ↦ Φ j r) * (syntheticTimeMatrix lam N)ᵀ := by
          rw [hV, Matrix.mul_one]

/-- Under `Vᴴ * V = 1`, the stacked frontal slices of `syntheticTensorX` and `syntheticTensorY`
are linearly consistent. -/
theorem isLinearlyConsistent_synthetic {n N q R : ℕ} {v : Fin R → Fin n → ℂ}
    (hV : (Matrix.of fun i r ↦ v r i)ᴴ * (Matrix.of fun i r ↦ v r i) = 1)
    (lam : Fin R → ℂ) (xInit : Fin q → ℝ) (γ : Fin R → ℝ) :
    IsLinearlyConsistent
      (hcatSlices fun j ↦ frontalSlice (syntheticTensorX v lam N xInit γ) j)
      (hcatSlices fun j ↦ frontalSlice (syntheticTensorY v lam N xInit γ) j) :=
  isLinearlyConsistent_of_eq_mul (A := syntheticOperator v lam) (by
    rw [mul_hcatSlices]
    exact congrArg hcatSlices
      (funext fun j ↦ (syntheticOperator_mul_frontalSlice hV lam xInit γ j).symm))

/-- Every matrix `V` over `[Field 𝕜] [StarRing 𝕜]` with `Vᴴ * V = 1` has full Kruskal rank
`V.kRank = R`. -/
theorem kRank_eq_of_conjTranspose_mul_self_eq_one {n R : ℕ} {𝕜 : Type*} [Field 𝕜] [StarRing 𝕜]
    {V : Matrix (Fin n) (Fin R) 𝕜} (hV : Vᴴ * V = 1) : V.kRank = R := by
  have hrank : V.rank = R := by
    refine le_antisymm (V.rank_le_card_width.trans_eq (Fintype.card_fin R)) ?_
    calc R = (1 : Matrix (Fin R) (Fin R) 𝕜).rank := by rw [Matrix.rank_one, Fintype.card_fin]
      _ = (Vᴴ * V).rank := by rw [hV]
      _ ≤ V.rank := rank_mul_le_right Vᴴ V
  simpa using (kRank_eq_card_iff_rank_eq_card (A := V)).mpr (by simpa using hrank)

/-- When `R ≤ N` and `lam : Fin R → ℂ` is injective and nowhere zero, `syntheticTimeMatrix lam N`
has full Kruskal rank `R`. -/
theorem kRank_syntheticTimeMatrix {N R : ℕ} (hRN : R ≤ N) {lam : Fin R → ℂ}
    (hinj : Function.Injective lam) (hnz : ∀ r, lam r ≠ 0) :
    (syntheticTimeMatrix lam N).kRank = R := by
  rw [syntheticTimeMatrix_def, dmdTimeMatrix_def]
  exact kRank_vandermonde_pow hRN hinj hnz

/-- When `R ≤ N` and `lam : Fin R → ℂ` is injective and nowhere zero,
`syntheticShiftTimeMatrix lam N` has full Kruskal rank `R`. -/
theorem kRank_syntheticShiftTimeMatrix {N R : ℕ} (hRN : R ≤ N) {lam : Fin R → ℂ}
    (hinj : Function.Injective lam) (hnz : ∀ r, lam r ≠ 0) :
    (syntheticShiftTimeMatrix lam N).kRank = R := by
  rw [syntheticShiftTimeMatrix_eq_mul_diagonal, kRank_mul_diagonal _ hnz]
  exact kRank_syntheticTimeMatrix hRN hinj hnz

/-- For `R = 2`, distinct exponents `γ 0 ≠ γ 1` and two distinct positive initial coordinates
`0 < xInit j₀` and `0 < xInit j₁` with `xInit j₀ ≠ xInit j₁`, `syntheticInitMatrix xInit γ`
has Kruskal rank `2`. -/
theorem kRank_syntheticInitMatrix_two_of_ne {q : ℕ} (xInit : Fin q → ℝ) (γ : Fin 2 → ℝ)
    (hγ : γ 0 ≠ γ 1) {j₀ j₁ : Fin q} (hx₀ : 0 < xInit j₀) (hx₁ : 0 < xInit j₁)
    (hne : xInit j₀ ≠ xInit j₁) :
    (syntheticInitMatrix xInit γ).kRank = 2 := by
  have hdetR : xInit j₀ ^ γ 0 * xInit j₁ ^ γ 1 - xInit j₀ ^ γ 1 * xInit j₁ ^ γ 0 ≠ 0 := by
    intro h0
    have heq : xInit j₀ ^ γ 0 * xInit j₁ ^ γ 1 = xInit j₀ ^ γ 1 * xInit j₁ ^ γ 0 :=
      sub_eq_zero.mp h0
    have hpow1 : xInit j₁ ^ γ 1 ≠ 0 := (Real.rpow_pos_of_pos hx₁ (γ 1)).ne'
    have hpow0 : xInit j₁ ^ γ 0 ≠ 0 := (Real.rpow_pos_of_pos hx₁ (γ 0)).ne'
    have hdiv : (xInit j₀ / xInit j₁) ^ γ 0 = (xInit j₀ / xInit j₁) ^ γ 1 := by
      rw [Real.div_rpow hx₀.le hx₁.le, Real.div_rpow hx₀.le hx₁.le, div_eq_div_iff hpow0 hpow1]
      exact heq
    have hratio_pos : 0 < xInit j₀ / xInit j₁ := div_pos hx₀ hx₁
    have hratio_ne : xInit j₀ / xInit j₁ ≠ 1 := fun h1 ↦ hne ((div_eq_one_iff_eq hx₁.ne').mp h1)
    exact hγ ((Real.rpow_right_inj hratio_pos hratio_ne).mp hdiv)
  let Φ := syntheticInitMatrix xInit γ
  have hdetC : Φ j₀ 0 * Φ j₁ 1 - Φ j₀ 1 * Φ j₁ 0 ≠ 0 := by
    intro hC
    apply hdetR
    apply Complex.ofReal_injective
    simpa [Φ, syntheticInitMatrix_apply] using hC
  have hli : LinearIndependent ℂ Φ.col := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have h0 := congrFun hc j₀
    have h1 := congrFun hc j₁
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col_apply, Pi.zero_apply,
      Fin.sum_univ_two] at h0 h1
    have hc0 : c 0 * (Φ j₀ 0 * Φ j₁ 1 - Φ j₀ 1 * Φ j₁ 0) = 0 := by
      calc c 0 * (Φ j₀ 0 * Φ j₁ 1 - Φ j₀ 1 * Φ j₁ 0)
          = (c 0 * Φ j₀ 0 + c 1 * Φ j₀ 1) * Φ j₁ 1 -
              (c 0 * Φ j₁ 0 + c 1 * Φ j₁ 1) * Φ j₀ 1 := by ring
        _ = 0 := by rw [h0, h1]; ring
    have hcz0 : c 0 = 0 := (mul_eq_zero.mp hc0).resolve_right hdetC
    have hc1 : c 1 * (Φ j₀ 0 * Φ j₁ 1 - Φ j₀ 1 * Φ j₁ 0) = 0 := by
      calc c 1 * (Φ j₀ 0 * Φ j₁ 1 - Φ j₀ 1 * Φ j₁ 0)
          = (c 0 * Φ j₁ 0 + c 1 * Φ j₁ 1) * Φ j₀ 0 -
              (c 0 * Φ j₀ 0 + c 1 * Φ j₀ 1) * Φ j₁ 0 := by ring
        _ = 0 := by rw [h0, h1]; ring
    have hcz1 : c 1 = 0 := (mul_eq_zero.mp hc1).resolve_right hdetC
    intro r; fin_cases r <;> [exact hcz0; exact hcz1]
  simpa using (kRank_eq_card_iff_linearIndependent (A := Φ)).mpr hli

/-- Specialization of `Matrix.kRank_syntheticInitMatrix_two_of_ne` under
`0 < xInit j₀ < xInit j₁`. -/
theorem kRank_syntheticInitMatrix_two {q : ℕ} (xInit : Fin q → ℝ) (γ : Fin 2 → ℝ)
    (hγ : γ 0 ≠ γ 1) {j₀ j₁ : Fin q} (hx₀ : 0 < xInit j₀) (hxlt : xInit j₀ < xInit j₁) :
    (syntheticInitMatrix xInit γ).kRank = 2 :=
  kRank_syntheticInitMatrix_two_of_ne xInit γ hγ hx₀ (hx₀.trans hxlt) hxlt.ne

/-- When `Vᴴ * V = 1`, `R ≤ N`, `lam` is injective and nowhere zero, and `0 < xInit j₀` for some
`j₀ : Fin q`, the horizontally stacked snapshot matrix `hcatSlices (frontalSlice X_ten)` has exact
rank `R`. -/
theorem rank_hcatSlices_syntheticTensorX_eq {n N q R : ℕ} {v : Fin R → Fin n → ℂ}
    (hV : (Matrix.of fun i r ↦ v r i)ᴴ * (Matrix.of fun i r ↦ v r i) = 1)
    (hRN : R ≤ N) {lam : Fin R → ℂ} (hinj : Function.Injective lam) (hnz : ∀ r, lam r ≠ 0)
    (xInit : Fin q → ℝ) (γ : Fin R → ℝ) {j₀ : Fin q} (hx₀ : 0 < xInit j₀) :
    (hcatSlices fun j ↦ frontalSlice (syntheticTensorX v lam N xInit γ) j).rank = R := by
  let V : Matrix (Fin n) (Fin R) ℂ := Matrix.of fun i r ↦ v r i
  let Φ : Matrix (Fin q) (Fin R) ℂ := syntheticInitMatrix xInit γ
  let S : Matrix (Fin N) (Fin R) ℂ := syntheticTimeMatrix lam N
  let X_all : Matrix (Fin n) (Fin q × Fin N) ℂ :=
    hcatSlices fun j ↦ frontalSlice (syntheticTensorX v lam N xInit γ) j
  let M : Matrix (Fin R) (Fin q × Fin N) ℂ :=
    Matrix.of fun r jt ↦ lam r ^ (jt.2.1 + 1) * Φ jt.1 r
  have hX_fac : X_all = V * M := by
    ext i ⟨j, t⟩
    dsimp only [X_all]
    rw [hcatSlices_apply, syntheticTensorX_def, frontalSlice_tcaReconstruct, Matrix.mul_apply]
    simp only [V, M, syntheticTimeMatrix_apply, of_apply]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hle : X_all.rank ≤ R :=
    hX_fac ▸ (rank_mul_le_left V M).trans (V.rank_le_card_width.trans_eq (Fintype.card_fin R))
  let P : Matrix (Fin q × Fin N) (Fin N) ℂ := Matrix.of fun jt t ↦ if jt = (j₀, t) then 1 else 0
  let D : Matrix (Fin R) (Fin R) ℂ := diagonal fun r ↦ Φ j₀ r
  let Dinv : Matrix (Fin R) (Fin R) ℂ := diagonal fun r ↦ (Φ j₀ r)⁻¹
  have hΦ_nz : ∀ r, Φ j₀ r ≠ 0 := fun r ↦ by
    simp only [Φ, syntheticInitMatrix_apply, Complex.ofReal_ne_zero]
    exact (Real.rpow_pos_of_pos hx₀ (γ r)).ne'
  have hDDinv : Dinv * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; funext r; exact inv_mul_cancel₀ (hΦ_nz r)
  have hXP : Dinv * (Vᴴ * (X_all * P)) = Sᵀ := by
    have h1 : X_all * P = V * D * Sᵀ := by
      ext i t
      rw [Matrix.mul_apply]
      have hsum : (∑ jt : Fin q × Fin N, X_all i jt * P jt t) = X_all i (j₀, t) := by
        rw [Finset.sum_eq_single (j₀, t)]
        · simp [P]
        · intro jt _ hne; simp [P, hne]
        · intro hmem; exact absurd (Finset.mem_univ _) hmem
      rw [hsum]
      dsimp only [X_all]
      rw [hcatSlices_apply, syntheticTensorX_def, frontalSlice_tcaReconstruct, Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.transpose_apply, syntheticTimeMatrix_apply,
        V, D, S, Φ]
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    calc Dinv * (Vᴴ * (X_all * P))
        = Dinv * ((Vᴴ * V) * D * Sᵀ) := by rw [h1]; simp only [Matrix.mul_assoc]
      _ = Sᵀ := by rw [hV, Matrix.one_mul, ← Matrix.mul_assoc, hDDinv, Matrix.one_mul]
  have hSk : S.kRank = R := kRank_syntheticTimeMatrix hRN hinj hnz
  have hSr : S.rank = R :=
    le_antisymm (S.rank_le_card_width.trans_eq (Fintype.card_fin R))
      (hSk.symm.trans_le S.kRank_le_rank)
  have hge : R ≤ X_all.rank := by
    calc R = Sᵀ.rank := by rw [Matrix.rank_transpose, hSr]
      _ = (Dinv * (Vᴴ * (X_all * P))).rank := by rw [hXP]
      _ ≤ (Vᴴ * (X_all * P)).rank := rank_mul_le_right _ _
      _ ≤ (X_all * P).rank := rank_mul_le_right _ _
      _ ≤ X_all.rank := rank_mul_le_left _ _
  exact le_antisymm hle hge

/-- **Exact DMD recovery for the synthetic system**: whenever `Vᴴ * V = 1` and the stacked
snapshot matrix `X_all = hcatSlices (frontalSlice X_ten)` has full row rank `n`, Exact DMD
recovers `syntheticOperator v lam` identically. -/
theorem exactDMD_synthetic_eq_syntheticOperator {n N q R : ℕ} {v : Fin R → Fin n → ℂ}
    (hV : (Matrix.of fun i r ↦ v r i)ᴴ * (Matrix.of fun i r ↦ v r i) = 1)
    (lam : Fin R → ℂ) (xInit : Fin q → ℝ) (γ : Fin R → ℝ)
    (hrank : (hcatSlices fun j ↦ frontalSlice (syntheticTensorX v lam N xInit γ) j).rank = n) :
    exactDMD
      (hcatSlices fun j ↦ frontalSlice (syntheticTensorX v lam N xInit γ) j)
      (hcatSlices fun j ↦ frontalSlice (syntheticTensorY v lam N xInit γ) j) =
      syntheticOperator v lam := by
  let X_all : Matrix (Fin n) (Fin q × Fin N) ℂ :=
    hcatSlices fun j ↦ frontalSlice (syntheticTensorX v lam N xInit γ) j
  let Y_all : Matrix (Fin n) (Fin q × Fin N) ℂ :=
    hcatSlices fun j ↦ frontalSlice (syntheticTensorY v lam N xInit γ) j
  have hY : Y_all = syntheticOperator v lam * X_all := by
    change hcatSlices (fun j ↦ frontalSlice (syntheticTensorY v lam N xInit γ) j) =
      syntheticOperator v lam *
        hcatSlices (fun j ↦ frontalSlice (syntheticTensorX v lam N xInit γ) j)
    rw [mul_hcatSlices]
    exact congrArg hcatSlices
      (funext fun j ↦ (syntheticOperator_mul_frontalSlice hV lam xInit γ j).symm)
  rw [exactDMD_def]
  change Y_all * X_all.pinv = syntheticOperator v lam
  rw [hY, Matrix.mul_assoc, mul_pinv_eq_one_of_rank_eq hrank, Matrix.mul_one]

/-- Exact DMD recovery when `R = n`, `Vᴴ * V = 1`, `R ≤ N`, `lam` is injective and nowhere zero,
and `0 < xInit j₀` for some `j₀ : Fin q`. -/
theorem exactDMD_synthetic_eq_of_eq_dim {n N q R : ℕ} (hRn : R = n) {v : Fin R → Fin n → ℂ}
    (hV : (Matrix.of fun i r ↦ v r i)ᴴ * (Matrix.of fun i r ↦ v r i) = 1)
    (hRN : R ≤ N) {lam : Fin R → ℂ} (hinj : Function.Injective lam) (hnz : ∀ r, lam r ≠ 0)
    (xInit : Fin q → ℝ) (γ : Fin R → ℝ) {j₀ : Fin q} (hx₀ : 0 < xInit j₀) :
    (hcatSlices fun j ↦ frontalSlice (syntheticTensorX v lam N xInit γ) j).rank = n ∧
      exactDMD
        (hcatSlices fun j ↦ frontalSlice (syntheticTensorX v lam N xInit γ) j)
        (hcatSlices fun j ↦ frontalSlice (syntheticTensorY v lam N xInit γ) j) =
        syntheticOperator v lam := by
  have hrank : (hcatSlices fun j ↦ frontalSlice (syntheticTensorX v lam N xInit γ) j).rank = n :=
    (rank_hcatSlices_syntheticTensorX_eq hV hRN hinj hnz xInit γ hx₀).trans hRn
  exact ⟨hrank, exactDMD_synthetic_eq_syntheticOperator hV lam xInit γ hrank⟩

end SyntheticSystem

/-! ### 4. Concrete `R = 2, n = 2, N = 100, q = 10` Section V witness (`line 280`) -/

section SectionVWitness

/-- Section V angular parameters `α₀ = 0.7418, α₁ = -0.2043` (`CHAOS_revision_1.tex:280`). -/
noncomputable def sectionVAlpha : Fin 2 → ℝ := ![0.7418, -0.2043]

/-- Section V growth/decay parameters `β₀ = 0.322, β₁ = -0.7883` (`CHAOS_revision_1.tex:280`). -/
noncomputable def sectionVBeta : Fin 2 → ℝ := ![0.322, -0.7883]

/-- Section V amplitude exponents `γ₀ = 0.3217, γ₁ = 1.4534` (`CHAOS_revision_1.tex:280`). -/
noncomputable def sectionVGamma : Fin 2 → ℝ := ![0.3217, 1.4534]

/-- Section V initial-condition grid `0.1, 0.2, …, 1.0` (`q = 10`, `CHAOS_revision_1.tex:267`). -/
noncomputable def sectionVXInit : Fin 10 → ℝ := fun j ↦ ((j.1 : ℝ) + 1) / 10

/-- Explicit orthonormal pair in `Fin 2 → ℂ` (`(-4/5, 3/5)` and `(3/5, 4/5)`). -/
noncomputable def sectionVModeVec : Fin 2 → Fin 2 → ℂ :=
  fun r i ↦ if r = 0 then (if i = 0 then ((-4 / 5 : ℝ) : ℂ) else ((3 / 5 : ℝ) : ℂ))
    else (if i = 0 then ((3 / 5 : ℝ) : ℂ) else ((4 / 5 : ℝ) : ℂ))

/-- Section V eigenvalues `lam r = syntheticEigval (α r) (β r)`. -/
noncomputable def sectionVLam : Fin 2 → ℂ :=
  fun r ↦ syntheticEigval (sectionVAlpha r) (sectionVBeta r)

private lemma sectionVModeVec_orthonormal :
    (Matrix.of fun i r ↦ sectionVModeVec r i)ᴴ *
      (Matrix.of fun i r ↦ sectionVModeVec r i) = 1 := by
  ext r s
  fin_cases r <;> fin_cases s <;>
    (simp [sectionVModeVec, Matrix.mul_apply, Fin.sum_univ_two]; norm_num;
      simp only [map_ofNat]; norm_num)

private lemma sectionVLam_injective : Function.Injective sectionVLam := by
  intro r₁ r₂ h
  fin_cases r₁ <;> fin_cases r₂
  · rfl
  · exact absurd h (syntheticEigval_ne_of_ne (by norm_num [sectionVBeta]))
  · exact absurd h (syntheticEigval_ne_of_ne (by norm_num [sectionVBeta]))
  · rfl

private lemma pow_mulVec_eigenvector_local {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {v : Fin n → ℂ} {lam : ℂ} (hv : A *ᵥ v = lam • v) (t : ℕ) :
    (A ^ t) *ᵥ v = lam ^ t • v := by
  induction t with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv, smul_smul, ← pow_succ]

/-- **Concrete Section V joint intended-domain witness** (`R = 2, n = 2, N = 100, q = 10`,
`CHAOS_revision_1.tex:280`): proves simultaneous satisfiability of mode orthonormality, growth of
mode `0` and decay of mode `1`, linear consistency, full-rank Exact DMD recovery of
`A = syntheticOperator sectionVModeVec sectionVLam` (`A.rank = 2`), `cpRank Y_ten = 2`,
`V.kRank = 2`, `S'.kRank = 2`, `Φ.kRank = 2` (`2 + 2 + 2 = 6 ≥ 6`), Lemma 2 optimality, and
repaired Lemma 3 uniqueness (both in shifted-time Section V form and DMD time-matrix form). -/
theorem sectionV_joint_witness :
    let V : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i r ↦ sectionVModeVec r i
    let S : Matrix (Fin 100) (Fin 2) ℂ := syntheticTimeMatrix sectionVLam 100
    let S' : Matrix (Fin 100) (Fin 2) ℂ := syntheticShiftTimeMatrix sectionVLam 100
    let Φ : Matrix (Fin 10) (Fin 2) ℂ := syntheticInitMatrix sectionVXInit sectionVGamma
    let X_ten := syntheticTensorX sectionVModeVec sectionVLam 100 sectionVXInit sectionVGamma
    let Y_ten := syntheticTensorY sectionVModeVec sectionVLam 100 sectionVXInit sectionVGamma
    let X_slices : Fin 10 → Matrix (Fin 2) (Fin 100) ℂ := fun j ↦ frontalSlice X_ten j
    let Y_slices : Fin 10 → Matrix (Fin 2) (Fin 100) ℂ := fun j ↦ frontalSlice Y_ten j
    let A : Matrix (Fin 2) (Fin 2) ℂ := syntheticOperator sectionVModeVec sectionVLam
    Vᴴ * V = 1 ∧
    (‖sectionVLam 1‖ < 1 ∧ 1 < ‖sectionVLam 0‖) ∧
    IsLinearlyConsistent (hcatSlices X_slices) (hcatSlices Y_slices) ∧
    (hcatSlices X_slices).rank = 2 ∧
    exactDMD (hcatSlices X_slices) (hcatSlices Y_slices) = A ∧
    A.rank = 2 ∧
    (∀ r, A *ᵥ sectionVModeVec r = sectionVLam r • sectionVModeVec r) ∧
    V.kRank = 2 ∧ S.kRank = 2 ∧ S'.kRank = 2 ∧ Φ.kRank = 2 ∧
    2 * 2 + 2 ≤ Φ.kRank + V.kRank + S'.kRank ∧
    cpRank Y_ten = 2 ∧
    IsOptimalTCADecomp Y_ten 2 V S' Φ ∧
    IsOptimalTCADecomp Y_ten 2 V S (Φ * diagonal sectionVLam) ∧
    (∀ (A' : Matrix (Fin 2) (Fin 2) ℂ) (B' : Matrix (Fin 100) (Fin 2) ℂ)
      (C' : Matrix (Fin 10) (Fin 2) ℂ),
      IsOptimalTCADecomp Y_ten 2 A' B' C' →
      ∃ (π : Equiv.Perm (Fin 2)) (α β γ : Fin 2 → ℂ),
        (∀ r, α r ≠ 0 ∧ β r ≠ 0 ∧ γ r ≠ 0) ∧
        (∀ r, α r * β r * γ r = 1) ∧
        (∀ r, A'.col (π r) = α r • V.col r) ∧
        (∀ r, B'.col (π r) = β r • S'.col r) ∧
        (∀ r, C'.col (π r) = γ r • Φ.col r)) ∧
    (∀ (A' : Matrix (Fin 2) (Fin 2) ℂ) (B' : Matrix (Fin 100) (Fin 2) ℂ)
      (C' : Matrix (Fin 10) (Fin 2) ℂ),
      IsOptimalTCADecomp Y_ten 2 A' B' C' →
      ∃ (π : Equiv.Perm (Fin 2)) (α β γ : Fin 2 → ℂ),
        (∀ r, α r ≠ 0 ∧ β r ≠ 0 ∧ γ r ≠ 0) ∧
        (∀ r, α r * β r * γ r = 1) ∧
        (∀ r, A'.col (π r) = α r • V.col r) ∧
        (∀ r, B'.col (π r) = β r • S.col r) ∧
        (∀ r, C'.col (π r) = γ r • (Φ * diagonal sectionVLam).col r) ∧
        ∀ r (t : Fin 100), B'.col (π r) t = β r * sectionVLam r ^ (t.1 + 1)) := by
  intro V S S' Φ X_ten Y_ten X_slices Y_slices A
  have hV : Vᴴ * V = 1 := sectionVModeVec_orthonormal
  have hlam_nz : ∀ r, sectionVLam r ≠ 0 := fun r ↦ syntheticEigval_ne_zero _ _
  have hlam_inj : Function.Injective sectionVLam := sectionVLam_injective
  have hgrowth : ‖sectionVLam 1‖ < 1 ∧ 1 < ‖sectionVLam 0‖ := by
    simp only [sectionVLam, norm_syntheticEigval, sectionVBeta, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact ⟨Real.exp_lt_one_iff.mpr (by norm_num), Real.one_lt_exp_iff.mpr (by norm_num)⟩
  have hlc : IsLinearlyConsistent (hcatSlices X_slices) (hcatSlices Y_slices) :=
    isLinearlyConsistent_synthetic hV sectionVLam sectionVXInit sectionVGamma
  have hx0 : 0 < sectionVXInit 0 := by norm_num [sectionVXInit]
  have hx09 : sectionVXInit 0 < sectionVXInit 9 := by norm_num [sectionVXInit]
  obtain ⟨hX_rank, hexact⟩ := exactDMD_synthetic_eq_of_eq_dim (n := 2) (N := 100) rfl
    hV (by decide) hlam_inj hlam_nz sectionVXInit sectionVGamma hx0
  have hArank : A.rank = 2 := rank_syntheticOperator_eq hV hlam_nz
  have hAeig : ∀ r, A *ᵥ sectionVModeVec r = sectionVLam r • sectionVModeVec r :=
    syntheticOperator_mulVec_of_orthonormal hV sectionVLam
  have hVk : V.kRank = 2 := kRank_eq_of_conjTranspose_mul_self_eq_one hV
  have hSk : S.kRank = 2 := kRank_syntheticTimeMatrix (by decide) hlam_inj hlam_nz
  have hS'k : S'.kRank = 2 := kRank_syntheticShiftTimeMatrix (by decide) hlam_inj hlam_nz
  have hΦk : Φ.kRank = 2 :=
    kRank_syntheticInitMatrix_two sectionVXInit sectionVGamma (by norm_num [sectionVGamma])
      hx0 hx09
  have hkrS' : 2 * 2 + 2 ≤ Φ.kRank + V.kRank + S'.kRank := by omega
  have hYrec : tcaReconstruct V S' Φ = Y_ten := rfl
  obtain ⟨hcp, huniqS'⟩ := tca_uniqueness_of_kRank hYrec (by omega)
  have hoptS' : IsOptimalTCADecomp Y_ten 2 V S' Φ :=
    isOptimalTCADecomp_of_tcaReconstruct_eq hYrec
  let ψ : Fin 2 → Fin 10 → ℂ := fun r j ↦ sectionVLam r * Φ j r
  let z₀ : Fin 10 → Fin 2 → ℂ := fun j ↦ ∑ r : Fin 2, ψ r j • sectionVModeVec r
  have hz₀ : ∀ j, z₀ j = ∑ r : Fin 2, ψ r j • sectionVModeVec r := fun _ ↦ rfl
  have heig_dmd : ∀ r, exactDMD (hcatSlices X_slices) (hcatSlices Y_slices) *ᵥ
      sectionVModeVec r = sectionVLam r • sectionVModeVec r := fun r ↦ by
    rw [hexact]; exact hAeig r
  have hXcol : ∀ j t, (X_slices j).col t =
      (exactDMD (hcatSlices X_slices) (hcatSlices Y_slices) ^ t.1) *ᵥ z₀ j := fun j t ↦ by
    rw [hexact]; ext i
    have hpow : (A ^ t.1) *ᵥ z₀ j =
        ∑ r : Fin 2, (sectionVLam r ^ (t.1 + 1) * Φ j r) • sectionVModeVec r := by
      simp only [z₀, Matrix.mulVec_sum, Matrix.mulVec_smul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [pow_mulVec_eigenvector_local (hAeig r) t.1, smul_smul]
      congr 1; dsimp only [ψ]; rw [pow_succ]; ring
    rw [hpow]
    dsimp only [X_slices, X_ten]
    rw [col_apply, syntheticTensorX_def, frontalSlice_tcaReconstruct]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, of_apply, syntheticTimeMatrix_apply, Φ]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have hΨ_eq : (Matrix.of fun j r ↦ ψ r j) = Φ * diagonal sectionVLam := by
    ext j r; simp [ψ, Matrix.mul_diagonal, mul_comm]
  have hstackY : stackFrontalSlices Y_slices = Y_ten := stackFrontalSlices_frontalSlice Y_ten
  have hoptS : IsOptimalTCADecomp Y_ten 2 V S (Φ * diagonal sectionVLam) := by
    have h2 := lemma2_dmd_isOptimalTCADecomp hlc heig_dmd hz₀ hXcol
    rw [hstackY, hΨ_eq] at h2
    exact h2.2.2.2
  have hkrS : 2 * 2 + 2 ≤ (Matrix.of fun j r ↦ ψ r j).kRank + V.kRank + S.kRank := by
    rw [hΨ_eq, kRank_mul_diagonal _ hlam_nz]; omega
  have hlem3 := lemma3_dmd_tca_exact_of_kRank hlc heig_dmd hz₀ hXcol hkrS
  have huniqS : ∀ (A' : Matrix (Fin 2) (Fin 2) ℂ) (B' : Matrix (Fin 100) (Fin 2) ℂ)
      (C' : Matrix (Fin 10) (Fin 2) ℂ),
      IsOptimalTCADecomp Y_ten 2 A' B' C' →
      ∃ (π : Equiv.Perm (Fin 2)) (α β γ : Fin 2 → ℂ),
        (∀ r, α r ≠ 0 ∧ β r ≠ 0 ∧ γ r ≠ 0) ∧
        (∀ r, α r * β r * γ r = 1) ∧
        (∀ r, A'.col (π r) = α r • V.col r) ∧
        (∀ r, B'.col (π r) = β r • S.col r) ∧
        (∀ r, C'.col (π r) = γ r • (Φ * diagonal sectionVLam).col r) ∧
        ∀ r (t : Fin 100), B'.col (π r) t = β r * sectionVLam r ^ (t.1 + 1) := by
    intro A' B' C' hopt
    rw [← hstackY] at hopt
    obtain ⟨π, α, β, γ, hnz, hprod, hA, hB, hC⟩ := hlem3.2 A' B' C' hopt
    refine ⟨π, α, β, γ, hnz, hprod, hA, hB, fun r ↦ ?_, fun r t ↦ ?_⟩
    · rw [← hΨ_eq]; exact hC r
    · rw [hB r, Pi.smul_apply, smul_eq_mul, col_apply]
      change β r * syntheticTimeMatrix sectionVLam 100 t r = β r * sectionVLam r ^ (t.1 + 1)
      rw [syntheticTimeMatrix_apply]
  exact ⟨hV, hgrowth, hlc, hX_rank, hexact, hArank, hAeig, hVk, hSk, hS'k, hΦk, hkrS', hcp,
    hoptS', hoptS, huniqS', huniqS⟩

end SectionVWitness

end Papers.arxiv_2101_00555
