module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
William T. Redman, "On Koopman Mode Decomposition and Tensor Component Analysis", arXiv:2101.00555
(2021), https://arxiv.org/abs/2101.00555, DOI 10.1063/5.0046325. Original paper copyright (c)
2021 the author, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import Mathlib.Algebra.Order.Star.Real
public import Papers.arxiv_2101_00555.Correspondence

/-!
# Statement Discrepancies and Sharp Repairs for arXiv:2101.00555

Lean 4 counterexamples (satisfying all standing and local assumptions) and sharp repairs for
statement discrepancies in William T. Redman, *On Koopman Mode Decomposition and Tensor Component
Analysis* (`arXiv:2101.00555`, `CHAOS_revision_1.tex`):

1. **Matrix `rank` vs. Kruskal rank `kRank`** (`CHAOS_revision_1.tex:219, 253`,
   Eq. (15) & Lemma 3): on an `n = 3, m = 3, q = 2, R = 3` sequential
   system on `ℝ³` satisfying every Section IV assumption (`exactDMD` recovers `diagonal ![1, 2, 3]`,
   slice/stacked linear consistency, full eigenbasis, `reducedDMD` rank `3`,
   `cpRank (stackFrontalSlices Y) = 3`, `Φ.rank + V.rank + S.rank = 8 ≥ 2 * 3 + 2`), uniqueness
   fails via `(kruskalErrAltA, kruskalErrAltB, kruskalErrPhi)` since `Φ.kRank = 1` gives
   `Φ.kRank + V.kRank + S.kRank = 7 < 8`. Replacing `rank` by `Matrix.kRank` yields sharp repairs
   (`tca_uniqueness_of_kRank` in `Correspondence`, `lemma3_repaired_of_kRank`,
   `lemma3_repaired_of_vandermonde`) verified on `kruskalRepair_uniqueness`.
2. **Initial-state expansion at rank `R = rank(\tilde{A})`** (`CHAOS_revision_1.tex:145`,
   Eq. (8)): on a `2 × 2` trajectory (`A = diagonal ![2, 0]`,
   `z₀ = ![1, 1]`, `m = 2`), `X` is invertible (linearly consistent), `exactDMD X Y = A` is
   diagonalizable with `A.rank = 1` and `reducedDMD.rank = 1`, yet `x₀ ∉ range(A)` admits no
   `1`-eigenvector expansion. We prove the sharp iff repair `x₀ ∈ LinearMap.range A.mulVecLin`
   (`mem_range_mulVecLin_iff_exists_eigensum`, `first_col_repaired_of_mem_range`) and the
   unconditional kernel-decoupled repair (`dmd_single_kernel_decoupled_repair`).
3. **Section V synthetic time vector exponent** (`CHAOS_revision_1.tex:267`): the literal formula
   `exp (2π i N α_r / 10 + β_r / 10)` omits `N` on `β_r / 10`, yielding constant modulus across
   time and breaking the line-269 shift (`syntheticLiteralTime_const_norm_and_shift_ne`), whereas
   `lam r ^ (t + 1)` gives shift and growth/decay (`syntheticTimeMatrix_shift_and_monotone`).

## Main declarations

- Erratum 1: `kruskalErrOp`, `kruskalErrInit`, `kruskalErrX`, `kruskalErrY`, `kruskalErrS`,
  `kruskalErrPhi`, `kruskalErrAltA`, `kruskalErrAltB`, `kruskalErr_isLinearlyConsistent`,
  `kruskalErr_exactDMD_eq`, `kruskalErrOp_eigenbasis`, `kruskalErr_rank_reducedDMD_eq`,
  `kruskalErr_exists_isReducedSVD`, `kruskalErr_cpRank_eq_three`, `kruskalErr_kRanks_eq`,
  `kruskalErr_ranks_eq`, `kruskalErrAlt_isOptimalTCADecomp`, `kruskalErrAlt_not_perm_scale`,
  `kruskalErr_not_isUniqueTensorRankDecomp`, `kruskal_errata_counterexample`,
  `lemma3_repaired_of_kRank`, `lemma3_repaired_of_vandermonde`, `kruskalRepair_uniqueness`.
- Erratum 2: `firstColErrOp`, `firstColErrInit`, `firstColErrX`, `firstColErrY`,
  `firstColErr_matrices_eq`, `firstColErrX_isUnit`, `firstColErr_isLinearlyConsistent`,
  `firstColErr_exactDMD_eq`, `firstColErr_eigenspace_top`, `firstColErr_ranks`,
  `firstColErr_exists_isReducedSVD`, `firstColErr_col_zero_notMem_range`,
  `firstColErr_not_exists_rank_one_eigensum`, `first_col_errata_counterexample`,
  `mem_range_mulVecLin_iff_exists_eigensum`, `first_col_repaired_of_mem_range`,
  `dmd_single_kernel_decoupled_repair`, `firstColErrRepair_repaired`,
  `firstColErr_kernel_decoupled`.
- Erratum 3: `syntheticLiteralTimeEntry`, `syntheticLiteralTime_const_norm_and_shift_ne`,
  `syntheticTimeMatrix_shift_and_monotone`.

## Source correspondence

- `CHAOS_revision_1.tex:219, 253` (Eq. (15), Lemma 3):
  `kruskal_errata_counterexample`, `lemma3_repaired_of_kRank`, `lemma3_repaired_of_vandermonde`.
- `CHAOS_revision_1.tex:145-171` (Eq. (8), Eq. (9),
  Eq. (10), Eq. (11)): `first_col_errata_counterexample`,
  `mem_range_mulVecLin_iff_exists_eigensum`, `first_col_repaired_of_mem_range`,
  `dmd_single_kernel_decoupled_repair`.
- `CHAOS_revision_1.tex:267, 269, 280`: `syntheticLiteralTimeEntry`,
  `syntheticLiteralTime_const_norm_and_shift_ne`, `syntheticTimeMatrix_shift_and_monotone`.

## Formalization Notes

1. Eq. (15) (line 219) and Lemma 3 (line 253) state ordinary matrix rank
   `rank` instead of Kruskal rank `kRank` (`Matrix.kRank`).
2. Eq. (8) (line 145) expands `x₀` in `R = rank(\tilde{A})` eigenvectors
   without requiring `x₀ ∈ range(A)` or retaining the `n - R` kernel eigenvectors for `x₀`.
3. Line 267 prints `\exp(2\pi i N \alpha_r / 10 + \beta_r / 10)` omitting the time factor `N` on
   `\beta_r / 10`.
-/

@[expose] public section

open scoped ComplexOrder

namespace Papers.arxiv_2101_00555

open Matrix

section Helpers
private lemma rank_eq_card_of_vecMul_injective {m : ℕ} {κ 𝕜 : Type*} [Field 𝕜]
    [PartialOrder 𝕜] [StarRing 𝕜] [StarOrderedRing 𝕜] [Fintype κ] {M : Matrix (Fin m) κ 𝕜}
    (hInj : Function.Injective M.vecMul) : M.rank = m := by
  classical
  have hunit := (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective M).mpr hInj
  have hmul := (M * Mᴴ).mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  refine le_antisymm (by simpa using M.rank_le_card_height) ?_
  calc m = (1 : Matrix (Fin m) (Fin m) 𝕜).rank := by rw [Matrix.rank_one, Fintype.card_fin]
    _ = ((M * Mᴴ) * (M * Mᴴ)⁻¹).rank := by rw [hmul]
    _ ≤ (M * Mᴴ).rank := Matrix.rank_mul_le_left _ _
    _ ≤ M.rank := Matrix.rank_mul_le_left _ _
private lemma exactDMD_eq_of_vecMul_injective {ι κ 𝕜 : Type*} [Field 𝕜] [PartialOrder 𝕜]
    [StarRing 𝕜] [StarOrderedRing 𝕜] [Fintype ι] [Fintype κ]
    {X Y : Matrix ι κ 𝕜} {A : Matrix ι ι 𝕜} (hY : Y = A * X) (hInj : Function.Injective X.vecMul) :
    exactDMD X Y = A := by
  classical
  have hunit := (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective X).mpr hInj
  have hmul : X * X.pinv = 1 := by
    rw [Matrix.pinv_eq_of_vecMul_injective hInj, ← Matrix.mul_assoc]
    exact (X * Xᴴ).mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  rw [exactDMD_def, hY, Matrix.mul_assoc, hmul, Matrix.mul_one]
private lemma isReducedSVD_map_ofReal {n m r : ℕ} {X : Matrix (Fin n) (Fin m) ℝ}
    {Q : Matrix (Fin n) (Fin r) ℝ} {σ : Fin r → ℝ} {V : Matrix (Fin m) (Fin r) ℝ}
    (hSVD : IsReducedSVD X r Q σ V) :
    IsReducedSVD (X.map Complex.ofReal) r (Q.map Complex.ofReal) σ (V.map Complex.ofReal) := by
  rcases isReducedSVD_iff.mp hSVD with ⟨hQ, hV, hσ, hX⟩
  refine isReducedSVD_iff.mpr ⟨?_, ?_, hσ, ?_⟩
  · ext i j; by_cases h : i = j <;> simpa [h, Matrix.mul_apply, Matrix.one_apply] using
      congrArg Complex.ofReal (congrFun (congrFun hQ i) j)
  · ext i j; by_cases h : i = j <;> simpa [h, Matrix.mul_apply, Matrix.one_apply] using
      congrArg Complex.ofReal (congrFun (congrFun hV i) j)
  · ext i j; have hij := congrArg Complex.ofReal (congrFun (congrFun hX i) j)
    rw [Matrix.mul_apply] at hij; rw [Matrix.mul_apply]; simp_rw [Matrix.mul_diagonal] at hij ⊢
    simpa [Matrix.map_apply, Matrix.conjTranspose_apply, Complex.ofReal_sum,
      Complex.ofReal_mul] using hij
private lemma exists_isReducedSVD_real_complex {n m r : ℕ} {X : Matrix (Fin n) (Fin m) ℝ}
    {XC : Matrix (Fin n) (Fin m) ℂ} (hmap : X.map Complex.ofReal = XC) (hr : X.rank = r) :
    (∃ Q σ V, IsReducedSVD X r Q σ V) ∧ (∃ Q σ V, IsReducedSVD XC r Q σ V) := by
  obtain ⟨Q, σ, V, hSVD⟩ := exists_isReducedSVD_real X
  rcases isReducedSVD_iff.mp hSVD with ⟨hQ, hV, hσ, hX⟩; let e : Fin X.rank ≃ Fin r := finCongr hr
  have hSVD' : IsReducedSVD X r (Q.submatrix id e.symm) (σ ∘ e.symm) (V.submatrix id e.symm) := by
    refine isReducedSVD_iff.mpr ⟨?_, ?_, fun i ↦ hσ (e.symm i), ?_⟩
    · ext i j; simpa [Matrix.mul_apply, e.symm_apply_eq, Matrix.one_apply] using
        congrFun (congrFun hQ (e.symm i)) (e.symm j)
    · ext i j; simpa [Matrix.mul_apply, e.symm_apply_eq, Matrix.one_apply] using
        congrFun (congrFun hV (e.symm i)) (e.symm j)
    · conv_lhs => rw [hX]
      ext i j; rw [Matrix.mul_apply, Matrix.mul_apply]; simp_rw [Matrix.mul_diagonal]
      simp only [Matrix.submatrix_apply, id_eq, Matrix.conjTranspose_apply, Function.comp_apply]
      exact (e.symm.sum_comp fun k ↦ Q i k * ↑(σ k) * star (V j k)).symm
  exact ⟨⟨_, _, _, hSVD'⟩, ⟨_, _, _, hmap ▸ isReducedSVD_map_ofReal hSVD'⟩⟩
private lemma diagonal_mulVec_single_one {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] (lam : Fin n → 𝕜)
    (r : Fin n) :
    diagonal lam *ᵥ (Pi.single r 1 : Fin n → 𝕜) = lam r • (Pi.single r 1 : Fin n → 𝕜) := by
  ext i; simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  split_ifs with h <;> simp [h]
private lemma linearIndependent_single_one {n : ℕ} {𝕜 : Type*} [CommRing 𝕜] :
    LinearIndependent 𝕜 (fun r : Fin n ↦ (Pi.single r 1 : Fin n → 𝕜)) := by
  rw [Fintype.linearIndependent_iff]; intro g hg r
  simpa [Finset.sum_apply, Pi.single_apply] using congrFun hg r
private lemma iSup_eigenspace_eq_top_of_full {n : ℕ} {𝕜 : Type*} [Field 𝕜]
    {A : Matrix (Fin n) (Fin n) 𝕜} {v : Fin n → Fin n → 𝕜} {lam : Fin n → 𝕜}
    (hli : LinearIndependent 𝕜 v) (heig : ∀ i, A *ᵥ v i = lam i • v i) :
    ⨆ μ : 𝕜, Module.End.eigenspace A.mulVecLin μ = ⊤ := by
  rw [eq_top_iff, ← Submodule.eq_top_of_finrank_eq (by
    rw [finrank_span_eq_card hli, Fintype.card_fin, Module.finrank_pi, Fintype.card_fin]),
    Submodule.span_le]
  rintro _ ⟨i, rfl⟩; exact SetLike.mem_coe.mpr
    (Submodule.mem_iSup_of_mem (lam i) (Module.End.mem_eigenspace_iff.mpr (heig i)))
private def fin332Equiv : (Fin 3 × Fin 3 × Fin 2) ≃ ((k : Fin 3) → Fin (![3, 3, 2] k)) where
  toFun abc k := match k with | ⟨0, _⟩ => abc.1 | ⟨1, _⟩ => abc.2.1 | ⟨2, _⟩ => abc.2.2
  invFun θ := (θ 0, θ 1, θ 2); left_inv := fun ⟨_, _, _⟩ ↦ rfl
  right_inv θ := funext fun k ↦ by fin_cases k <;> rfl
end Helpers

/-! ### 1. Erratum 1: Matrix `rank` vs Kruskal `kRank` (Eq. (15) & Lemma 3) -/

section Erratum1Defs
/-- Diagonal transition operator `diag(1, 2, 3)` on `𝕜³` for the Lemma 3 counterexample. -/
def kruskalErrOp {𝕜 : Type*} [Semiring 𝕜] : Matrix (Fin 3) (Fin 3) 𝕜 := diagonal ![1, 2, 3]
theorem kruskalErrOp_def {𝕜 : Type*} [Semiring 𝕜] :
    (kruskalErrOp : Matrix (Fin 3) (Fin 3) 𝕜) = diagonal ![1, 2, 3] := rfl
@[simp, grind =] theorem kruskalErrOp_apply {𝕜 : Type*} [Semiring 𝕜] (i j : Fin 3) :
    (kruskalErrOp : Matrix (Fin 3) (Fin 3) 𝕜) i j =
      if i = j then (![1, 2, 3] : Fin 3 → 𝕜) i else 0 := Matrix.diagonal_apply ![1, 2, 3] i j
/-- Initial states `z₀ 0 = ![1, 1, 0]` and `z₀ 1 = ![0, 0, 1]` for the `q = 2` system. -/
def kruskalErrInit {𝕜 : Type*} [Semiring 𝕜] (j : Fin 2) : Fin 3 → 𝕜 :=
  if j = 0 then ![1, 1, 0] else ![0, 0, 1]
theorem kruskalErrInit_def {𝕜 : Type*} [Semiring 𝕜] (j : Fin 2) :
    (kruskalErrInit j : Fin 3 → 𝕜) = if j = 0 then ![1, 1, 0] else ![0, 0, 1] := rfl
@[simp, grind =] theorem kruskalErrInit_apply {𝕜 : Type*} [Semiring 𝕜] (j : Fin 2) (i : Fin 3) :
    (kruskalErrInit j : Fin 3 → 𝕜) i = (if j = 0 then ![1, 1, 0] else ![0, 0, 1]) i := rfl
/-- Snapshot matrix `X j = snapshotMatrixX (kruskalErrOp *ᵥ ·) (kruskalErrInit j) 3`. -/
def kruskalErrX {𝕜 : Type*} [Semiring 𝕜] (j : Fin 2) : Matrix (Fin 3) (Fin 3) 𝕜 :=
  snapshotMatrixX (kruskalErrOp *ᵥ ·) (kruskalErrInit j) 3
theorem kruskalErrX_def {𝕜 : Type*} [Semiring 𝕜] (j : Fin 2) :
    (kruskalErrX j : Matrix (Fin 3) (Fin 3) 𝕜) =
      snapshotMatrixX (kruskalErrOp *ᵥ ·) (kruskalErrInit j) 3 := rfl
@[simp, grind =] theorem kruskalErrX_apply {𝕜 : Type*} [Semiring 𝕜] (j : Fin 2) (i k : Fin 3) :
    (kruskalErrX j : Matrix (Fin 3) (Fin 3) 𝕜) i k =
      snapshotSeq (kruskalErrOp *ᵥ ·) (kruskalErrInit j) k.1 i := rfl
/-- Shifted snapshot matrix `Y j = snapshotMatrixY (kruskalErrOp *ᵥ ·) (kruskalErrInit j) 3`. -/
def kruskalErrY {𝕜 : Type*} [Semiring 𝕜] (j : Fin 2) : Matrix (Fin 3) (Fin 3) 𝕜 :=
  snapshotMatrixY (kruskalErrOp *ᵥ ·) (kruskalErrInit j) 3
theorem kruskalErrY_def {𝕜 : Type*} [Semiring 𝕜] (j : Fin 2) :
    (kruskalErrY j : Matrix (Fin 3) (Fin 3) 𝕜) =
      snapshotMatrixY (kruskalErrOp *ᵥ ·) (kruskalErrInit j) 3 := rfl
@[simp, grind =] theorem kruskalErrY_apply {𝕜 : Type*} [Semiring 𝕜] (j : Fin 2) (i k : Fin 3) :
    (kruskalErrY j : Matrix (Fin 3) (Fin 3) 𝕜) i k =
      snapshotSeq (kruskalErrOp *ᵥ ·) (kruskalErrInit j) (k.1 + 1) i := rfl
/-- DMD time-evolution matrix `S = dmdTimeMatrix ![1, 2, 3] 3` for Erratum 1. -/
def kruskalErrS : Matrix (Fin 3) (Fin 3) ℂ := dmdTimeMatrix ![1, 2, 3] 3
theorem kruskalErrS_def : kruskalErrS = dmdTimeMatrix ![1, 2, 3] 3 := rfl
@[simp, grind =] theorem kruskalErrS_apply (k r : Fin 3) :
    kruskalErrS k r = (![1, 2, 3] : Fin 3 → ℂ) r ^ (k.1 + 1) := rfl
/-- Eigenfunction amplitude matrix `Φ = Matrix.of ![![1, 1, 0], ![0, 0, 1]]`. -/
def kruskalErrPhi : Matrix (Fin 2) (Fin 3) ℂ := Matrix.of ![![1, 1, 0], ![0, 0, 1]]
theorem kruskalErrPhi_def : kruskalErrPhi = Matrix.of ![![1, 1, 0], ![0, 0, 1]] := rfl
@[simp, grind =] theorem kruskalErrPhi_apply (j : Fin 2) (r : Fin 3) :
    kruskalErrPhi j r = (![![1, 1, 0], ![0, 0, 1]] : Fin 2 → Fin 3 → ℂ) j r := rfl
/-- Alternative factor `A'` with columns `![1, 1, 0]`, `![0, 1, 0]`, `![0, 0, 1]`. -/
def kruskalErrAltA : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of ![![1, 0, 0], ![1, 1, 0], ![0, 0, 1]]
theorem kruskalErrAltA_def : kruskalErrAltA = Matrix.of ![![1, 0, 0], ![1, 1, 0], ![0, 0, 1]] := rfl
@[simp, grind =] theorem kruskalErrAltA_apply (i r : Fin 3) :
    kruskalErrAltA i r = (![![1, 0, 0], ![1, 1, 0], ![0, 0, 1]] : Fin 3 → Fin 3 → ℂ) i r := rfl
/-- Alternative factor `B'` with columns `S.col 0`, `S.col 1 - S.col 0`, `S.col 2`. -/
def kruskalErrAltB : Matrix (Fin 3) (Fin 3) ℂ := Matrix.of fun k r ↦
  if r = 0 then kruskalErrS k 0 else if r = 1 then kruskalErrS k 1 - kruskalErrS k 0
    else kruskalErrS k 2
theorem kruskalErrAltB_def : kruskalErrAltB = Matrix.of fun k r ↦ if r = 0 then kruskalErrS k 0
    else if r = 1 then kruskalErrS k 1 - kruskalErrS k 0 else kruskalErrS k 2 := rfl
@[simp, grind =] theorem kruskalErrAltB_apply (k r : Fin 3) :
    kruskalErrAltB k r = (if r = 0 then kruskalErrS k 0
      else if r = 1 then kruskalErrS k 1 - kruskalErrS k 0 else kruskalErrS k 2) := rfl
end Erratum1Defs

section Erratum1Proofs
private lemma kruskalErr_vecMul_injective {𝕜 : Type*} [Field 𝕜] :
    Function.Injective (hcatSlices (kruskalErrX (𝕜 := 𝕜))).vecMul := by
  intro x y hxy
  have h10 : x 2 = y 2 := by simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three, kruskalErrOp_def,
    kruskalErrInit_def] using congrFun hxy (1, 0)
  have h00 : x 0 + x 1 = y 0 + y 1 := by simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three,
    kruskalErrOp_def, kruskalErrInit_def] using congrFun hxy (0, 0)
  have h01 : x 0 + x 1 * 2 = y 0 + y 1 * 2 := by
    simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three, kruskalErrOp_def, kruskalErrInit_def,
      Matrix.mulVec] using congrFun hxy (0, 1)
  have hx1 : x 1 = y 1 := by linear_combination h01 - h00
  ext i; fin_cases i <;> simp [show x 0 = y 0 by linear_combination h00 - hx1, hx1, h10]
private lemma kruskalErr_submatrix_exactDMD {𝕜 : Type*} [RCLike 𝕜] :
    let H := (hcatSlices (kruskalErrX (𝕜 := 𝕜))).submatrix id finProdFinEquiv.symm
    let HY := (hcatSlices (kruskalErrY (𝕜 := 𝕜))).submatrix id finProdFinEquiv.symm
    H.rank = 3 ∧ exactDMD H HY = kruskalErrOp := by
  intro H HY
  have hInj : Function.Injective H.vecMul := fun x y hxy ↦ kruskalErr_vecMul_injective (by
    ext jk; simpa [H, Matrix.vecMul_eq_sum] using congrFun hxy (finProdFinEquiv jk))
  have hHY : HY = kruskalErrOp * H := by
    ext i p; simp only [HY, H, Matrix.submatrix_apply, id_eq, hcatSlices_apply, Matrix.mul_apply,
      kruskalErrY_apply, kruskalErrX_apply, snapshotSeq_succ]; simp [Matrix.mulVec, dotProduct]
  exact ⟨rank_eq_card_of_vecMul_injective hInj, exactDMD_eq_of_vecMul_injective hHY hInj⟩
/-- Each slice `(kruskalErrX j, kruskalErrY j)` and `(hcatSlices kruskalErrX,
hcatSlices kruskalErrY)` are linearly consistent over `[RCLike 𝕜]`. -/
theorem kruskalErr_isLinearlyConsistent {𝕜 : Type*} [RCLike 𝕜] :
    (∀ j : Fin 2, IsLinearlyConsistent (kruskalErrX (𝕜 := 𝕜) j) (kruskalErrY (𝕜 := 𝕜) j)) ∧
      IsLinearlyConsistent (hcatSlices (kruskalErrX (𝕜 := 𝕜)))
        (hcatSlices (kruskalErrY (𝕜 := 𝕜))) :=
  ⟨fun _ ↦ isLinearlyConsistent_of_eq_mul (snapshotMatrixY_eq_mul_snapshotMatrixX _ _ 3),
   isLinearlyConsistent_of_eq_mul (A := kruskalErrOp) (by
     rw [mul_hcatSlices]; congr 1; funext j; exact snapshotMatrixY_eq_mul_snapshotMatrixX _ _ 3)⟩
/-- Exact DMD on `(hcatSlices kruskalErrX, hcatSlices kruskalErrY)` recovers `kruskalErrOp`. -/
theorem kruskalErr_exactDMD_eq {𝕜 : Type*} [RCLike 𝕜] :
    exactDMD (hcatSlices (kruskalErrX (𝕜 := 𝕜))) (hcatSlices (kruskalErrY (𝕜 := 𝕜))) =
      kruskalErrOp := exactDMD_eq_of_vecMul_injective (by
  rw [mul_hcatSlices]; congr 1; funext j; exact snapshotMatrixY_eq_mul_snapshotMatrixX _ _ 3)
  kruskalErr_vecMul_injective
/-- `kruskalErrOp` has full eigenbasis `Pi.single r 1`, eigenvalues `![1, 2, 3]`, spanning
eigenspaces, and rank `3` over `[RCLike 𝕜]`. -/
theorem kruskalErrOp_eigenbasis {𝕜 : Type*} [RCLike 𝕜] :
    (∀ r : Fin 3, (kruskalErrOp (𝕜 := 𝕜)) *ᵥ (Pi.single r 1 : Fin 3 → 𝕜) =
        (![1, 2, 3] r : 𝕜) • (Pi.single r 1 : Fin 3 → 𝕜)) ∧
      LinearIndependent 𝕜 (fun r : Fin 3 ↦ (Pi.single r 1 : Fin 3 → 𝕜)) ∧
      (⨆ μ : 𝕜, Module.End.eigenspace (kruskalErrOp (𝕜 := 𝕜)).mulVecLin μ = ⊤) ∧
      (kruskalErrOp (𝕜 := 𝕜)).rank = 3 := by
  have heig := diagonal_mulVec_single_one (![1, 2, 3] : Fin 3 → 𝕜)
  have hrank : (kruskalErrOp (𝕜 := 𝕜)).rank = 3 := by
    rw [kruskalErrOp_def, Matrix.rank_diagonal]
    simpa using Fintype.card_congr (Equiv.subtypeUnivEquiv fun i : Fin 3 ↦
      show (![1, 2, 3] : Fin 3 → 𝕜) i ≠ 0 by fin_cases i <;> norm_num)
  exact ⟨heig, linearIndependent_single_one,
    iSup_eigenspace_eq_top_of_full linearIndependent_single_one heig, hrank⟩
/-- Every reduced SVD of the column-reindexed stacked snapshots has inner size `3` and
`reducedDMD` rank `3`. -/
theorem kruskalErr_rank_reducedDMD_eq {𝕜 : Type*} [RCLike 𝕜] {r : ℕ}
    {Q : Matrix (Fin 3) (Fin r) 𝕜} {σ : Fin r → ℝ} {V : Matrix (Fin 6) (Fin r) 𝕜}
    (hSVD : IsReducedSVD ((hcatSlices (kruskalErrX (𝕜 := 𝕜))).submatrix id finProdFinEquiv.symm)
      r Q σ V) : r = 3 ∧
      (reducedDMD Q ((hcatSlices (kruskalErrY (𝕜 := 𝕜))).submatrix id finProdFinEquiv.symm)
        V σ).rank = 3 := by
  obtain ⟨hHrank, hexact⟩ := kruskalErr_submatrix_exactDMD (𝕜 := 𝕜)
  exact ⟨hSVD.rank_eq.symm.trans hHrank, by
    rw [rank_reducedDMD_eq_of_diagonalizable hSVD (hexact ▸ kruskalErrOp_eigenbasis.2.2.1),
      hexact]; exact kruskalErrOp_eigenbasis.2.2.2⟩
/-- Existence of a rank-`3` reduced SVD of the column-reindexed stacked snapshots over `ℝ` and `ℂ`
with `reducedDMD` rank `3`. -/
theorem kruskalErr_exists_isReducedSVD :
    (∃ Q σ V, IsReducedSVD
      ((hcatSlices (kruskalErrX (𝕜 := ℝ))).submatrix id finProdFinEquiv.symm) 3 Q σ V ∧
      (reducedDMD Q ((hcatSlices (kruskalErrY (𝕜 := ℝ))).submatrix id finProdFinEquiv.symm)
        V σ).rank = 3) ∧
    (∃ Q σ V, IsReducedSVD
      ((hcatSlices (kruskalErrX (𝕜 := ℂ))).submatrix id finProdFinEquiv.symm) 3 Q σ V ∧
      (reducedDMD Q ((hcatSlices (kruskalErrY (𝕜 := ℂ))).submatrix id finProdFinEquiv.symm)
        V σ).rank = 3) := by
  have hHmap : ((hcatSlices (kruskalErrX (𝕜 := ℝ))).submatrix id
      finProdFinEquiv.symm).map Complex.ofReal =
      (hcatSlices (kruskalErrX (𝕜 := ℂ))).submatrix id finProdFinEquiv.symm := by
    ext i p; simp only [Matrix.map_apply, Matrix.submatrix_apply, id_eq, hcatSlices_apply,
      kruskalErrX_apply]
    rcases finProdFinEquiv.symm p with ⟨j, k⟩; fin_cases j <;> fin_cases i <;> fin_cases k <;>
      simp [kruskalErrOp_def, kruskalErrInit_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  obtain ⟨⟨Q, σ, V, hSVD⟩, ⟨QC, σC, VC, hSVDC⟩⟩ :=
    exists_isReducedSVD_real_complex hHmap (kruskalErr_submatrix_exactDMD (𝕜 := ℝ)).1
  exact ⟨⟨Q, σ, V, hSVD, (kruskalErr_rank_reducedDMD_eq hSVD).2⟩,
    ⟨QC, σC, VC, hSVDC, (kruskalErr_rank_reducedDMD_eq hSVDC).2⟩⟩
/-- Initial states `kruskalErrInit` expand in columns of `V = 1` via `kruskalErrPhi`. -/
theorem kruskalErrInit_eq_sum_phi (j : Fin 2) :
    (kruskalErrInit j : Fin 3 → ℂ) =
      ∑ r : Fin 3, kruskalErrPhi j r • (1 : Matrix (Fin 3) (Fin 3) ℂ).col r := by
  fin_cases j <;> ext i <;> fin_cases i <;> simp [Fin.sum_univ_three, kruskalErrPhi_def]
private lemma kruskalErr_tcaReconstruct_of {𝕜 : Type} [CommRing 𝕜] :
    tcaReconstruct (1 : Matrix (Fin 3) (Fin 3) 𝕜)
      (Matrix.of fun k r ↦ (![1, 2, 3] : Fin 3 → 𝕜) r ^ (k.1 + 1))
      (Matrix.of ![![1, 1, 0], ![0, 0, 1]]) = stackFrontalSlices (kruskalErrY (𝕜 := 𝕜)) := by
  ext θ; obtain ⟨⟨i, k, j⟩, rfl⟩ := fin332Equiv.surjective θ
  rw [tcaReconstruct_apply, stackFrontalSlices_apply]
  have heq : (fin332Equiv (i, k, j) 0 : Fin 3) = i ∧ (fin332Equiv (i, k, j) 1 : Fin 3) = k ∧
      (fin332Equiv (i, k, j) 2 : Fin 2) = j := ⟨rfl, rfl, rfl⟩
  rw [heq.1, heq.2.1, heq.2.2]; fin_cases i <;> fin_cases k <;> fin_cases j <;>
    simp [Fin.sum_univ_three, kruskalErrY_apply, kruskalErrOp_def, kruskalErrInit_def,
      Matrix.one_apply, Matrix.mulVec, dotProduct] <;> norm_num
/-- The DMD factor triple `(1, kruskalErrS, kruskalErrPhi)` reconstructs
`stackFrontalSlices (kruskalErrY (𝕜 := ℂ))` exactly. -/
theorem kruskalErr_tcaReconstruct_eq :
    tcaReconstruct (1 : Matrix (Fin 3) (Fin 3) ℂ) kruskalErrS kruskalErrPhi =
      stackFrontalSlices (kruskalErrY (𝕜 := ℂ)) := kruskalErr_tcaReconstruct_of
private lemma kruskalErr_modeUnfold_rank {𝕜 : Type} [RCLike 𝕜] :
    (modeUnfold (0 : Fin 3) (stackFrontalSlices (kruskalErrY (𝕜 := 𝕜)))).rank = 3 := by
  let T := stackFrontalSlices (kruskalErrY (𝕜 := 𝕜))
  refine le_antisymm ((modeUnfold 0 T).rank_le_card_height.trans_eq (Fintype.card_fin 3)) ?_
  rw [Matrix.rank_eq_finrank_span_cols]
  let mkCol (a b : ℕ) (ha : a < 3) (hb : b < 2) :
      (j : {j : Fin 3 // j ≠ 0}) → Fin (![3, 3, 2] j.1) := fun ⟨j, hj⟩ ↦ ⟨if j = 1 then a else b,
    by rcases j with ⟨j, _⟩; match j with
      | 0 => exact absurd rfl hj | 1 => exact ha | 2 => exact hb | _ + 3 => omega⟩
  let cols := ![mkCol 0 0 (by decide) (by decide), mkCol 1 0 (by decide) (by decide),
    mkCol 0 1 (by decide) (by decide)]
  have hc : ∀ (i : Fin (![3, 3, 2] 0)) (r : Fin 3), (modeUnfold 0 T).col (cols r) i =
      (![![1, 1, 0], ![2, 4, 0], ![0, 0, 3]] : Fin 3 → Fin 3 → 𝕜) ⟨i.1, i.isLt⟩ r := fun i r ↦ by
    rw [Matrix.col_apply, modeUnfold_apply]; rcases i with ⟨v, hv⟩; change v < 3 at hv
    rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2) with rfl | rfl | rfl <;> fin_cases r <;> first
      | (simp [T, stackFrontalSlices_apply, kruskalErrY_apply, kruskalErrOp_def,
          kruskalErrInit_def, cols, mkCol, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; done)
      | (simp [T, stackFrontalSlices_apply, kruskalErrY_apply, kruskalErrOp_def,
          kruskalErrInit_def, cols, mkCol, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; norm_num)
  have hli : LinearIndependent 𝕜 (fun r : Fin 3 ↦ (modeUnfold 0 T).col (cols r)) := by
    rw [Fintype.linearIndependent_iff]; intro g hg r
    have h0 := congrFun hg ⟨0, by decide⟩; have h1 := congrFun hg ⟨1, by decide⟩
    have h2 := congrFun hg ⟨2, by decide⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hc,
      Fin.sum_univ_three] at h0 h1 h2; norm_num at h0 h1 h2
    have hg1 : g 1 = 0 := (mul_eq_zero.mp (by
      linear_combination h1 - 2 * h0 : (2 : 𝕜) * g 1 = 0)).resolve_left two_ne_zero
    fin_cases r <;> simp [show g 0 = 0 by linear_combination h0 - hg1, hg1, h2]
  have : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range (modeUnfold 0 T).col)) :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)
  exact (by rw [finrank_span_eq_card hli, Fintype.card_fin] : 3 = _).trans_le
    (Submodule.finrank_mono (Submodule.span_mono (by rintro _ ⟨r, rfl⟩; exact ⟨cols r, rfl⟩)))
/-- `stackFrontalSlices kruskalErrY` has CP rank `3` over both `ℂ` and `ℝ`. -/
theorem kruskalErr_cpRank_eq_three :
    cpRank (stackFrontalSlices (kruskalErrY (𝕜 := ℂ))) = 3 ∧
      cpRank (stackFrontalSlices (kruskalErrY (𝕜 := ℝ))) = 3 :=
  have hcp : ∀ {𝕜 : Type} [RCLike 𝕜], cpRank (stackFrontalSlices (kruskalErrY (𝕜 := 𝕜))) = 3 := by
    intro 𝕜 _; refine le_antisymm ?_ (kruskalErr_modeUnfold_rank.symm.trans_le
      (rank_modeUnfold_le_cpRank 0 _))
    rw [← kruskalErr_tcaReconstruct_of (𝕜 := 𝕜)]; exact cpRank_tcaReconstruct_le _ _ _
  ⟨hcp, hcp⟩
/-- Kruskal ranks of `(kruskalErrPhi, 1, kruskalErrS)` are `(1, 3, 3)`, summing to `7 < 8`,
diagnosing why Eq. (15) fails when `rank` replaces `kRank`. -/
theorem kruskalErr_kRanks_eq :
    kruskalErrPhi.kRank = 1 ∧ (1 : Matrix (Fin 3) (Fin 3) ℂ).kRank = 3 ∧ kruskalErrS.kRank = 3 ∧
      kruskalErrPhi.kRank + (1 : Matrix (Fin 3) (Fin 3) ℂ).kRank + kruskalErrS.kRank = 7 ∧
      kruskalErrPhi.kRank + (1 : Matrix (Fin 3) (Fin 3) ℂ).kRank + kruskalErrS.kRank <
        2 * 3 + 2 := by
  have hPhi01 : kruskalErrPhi.col 0 = kruskalErrPhi.col 1 := by
    ext j; fin_cases j <;> simp [kruskalErrPhi_def]
  have hPhi : kruskalErrPhi.kRank = 1 := le_antisymm (Nat.le_of_not_lt fun hgt ↦
      ((two_le_kRank_iff (by simp) (A := kruskalErrPhi)).mp hgt).2 0 1 (by decide)
      (hPhi01 ▸ Submodule.mem_span_singleton_self _)) (one_le_kRank_iff.mpr fun r h0 ↦ by
        fin_cases r <;> exact (one_ne_zero : (1 : ℂ) ≠ 0) (by
          first | simpa [kruskalErrPhi_def] using congrFun h0 0
                | simpa [kruskalErrPhi_def] using congrFun h0 1))
  have hV : (1 : Matrix (Fin 3) (Fin 3) ℂ).kRank = 3 := by
    simpa [Fintype.card_fin] using
      (kRank_eq_card_iff_rank_eq_card (A := (1 : Matrix (Fin 3) (Fin 3) ℂ))).mpr (by simp)
  have hS : kruskalErrS.kRank = 3 := by
    rw [kruskalErrS_def, dmdTimeMatrix_def]
    exact kRank_vandermonde_pow (lam := ![1, 2, 3]) le_rfl (fun a b h ↦ by
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by norm_num))
      (fun r ↦ by fin_cases r <;> norm_num)
  exact ⟨hPhi, hV, hS, by omega, by omega⟩
/-- Ordinary matrix ranks of `(kruskalErrPhi, 1, kruskalErrS)` are `(2, 3, 3)`, summing to
`8 ≥ 2 * 3 + 2`. -/
theorem kruskalErr_ranks_eq :
    kruskalErrPhi.rank = 2 ∧ (1 : Matrix (Fin 3) (Fin 3) ℂ).rank = 3 ∧ kruskalErrS.rank = 3 ∧
      2 * 3 + 2 ≤ kruskalErrPhi.rank + (1 : Matrix (Fin 3) (Fin 3) ℂ).rank + kruskalErrS.rank := by
  have hPhi_ge : 2 ≤ kruskalErrPhi.rank := by
    rw [Matrix.rank_eq_finrank_span_cols]; let e : Fin 2 → Fin 3 := ![0, 2]
    have hli : LinearIndependent ℂ (kruskalErrPhi.col ∘ e) := by
      rw [Fintype.linearIndependent_iff]; intro g hg j
      have h0 := congrFun hg 0; have h1 := congrFun hg 1
      simp only [Fin.sum_univ_two, Function.comp_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.col_apply, Pi.zero_apply, e, kruskalErrPhi_apply] at h0 h1
      norm_num at h0 h1; fin_cases j <;> simp [h0, h1]
    have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range kruskalErrPhi.col)) :=
      FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
    exact (by rw [finrank_span_eq_card hli, Fintype.card_fin] : 2 = _).trans_le
      (Submodule.finrank_mono (Submodule.span_mono (Set.range_comp_subset_range _ _)))
  have hS : kruskalErrS.rank = 3 := by simpa [Fintype.card_fin] using
    (kRank_eq_card_iff_rank_eq_card (A := kruskalErrS)).mp kruskalErr_kRanks_eq.2.2.1
  have hPhi : kruskalErrPhi.rank = 2 :=
    le_antisymm (by simpa [Fintype.card_fin] using kruskalErrPhi.rank_le_card_height) hPhi_ge
  have hV : (1 : Matrix (Fin 3) (Fin 3) ℂ).rank = 3 := by rw [Matrix.rank_one, Fintype.card_fin]
  exact ⟨hPhi, hV, hS, by omega⟩
/-- Column identities for the alternative factor matrices `kruskalErrAltA` and `kruskalErrAltB`. -/
theorem kruskalErrAlt_cols :
    kruskalErrAltA.col 0 = ![1, 1, 0] ∧ kruskalErrAltA.col 1 = ![0, 1, 0] ∧
      kruskalErrAltA.col 2 = ![0, 0, 1] ∧ kruskalErrAltB.col 0 = kruskalErrS.col 0 ∧
      kruskalErrAltB.col 1 = kruskalErrS.col 1 - kruskalErrS.col 0 ∧
      kruskalErrAltB.col 2 = kruskalErrS.col 2 :=
  ⟨by ext i; fin_cases i <;> simp [kruskalErrAltA_def],
   by ext i; fin_cases i <;> simp [kruskalErrAltA_def],
   by ext i; fin_cases i <;> simp [kruskalErrAltA_def], rfl,
   by ext k; simp [kruskalErrAltB_def], rfl⟩
/-- The alternative triple `(kruskalErrAltA, kruskalErrAltB, kruskalErrPhi)` reconstructs
`stackFrontalSlices (kruskalErrY (𝕜 := ℂ))` exactly. -/
theorem kruskalErrAlt_tcaReconstruct_eq :
    tcaReconstruct kruskalErrAltA kruskalErrAltB kruskalErrPhi =
      stackFrontalSlices (kruskalErrY (𝕜 := ℂ)) := by
  rw [← kruskalErr_tcaReconstruct_eq]
  ext θ; obtain ⟨⟨i, k, j⟩, rfl⟩ := fin332Equiv.surjective θ
  simp only [tcaReconstruct_apply, Fin.sum_univ_three]
  have heq : (fin332Equiv (i, k, j) 0 : Fin 3) = i ∧ (fin332Equiv (i, k, j) 1 : Fin 3) = k ∧
      (fin332Equiv (i, k, j) 2 : Fin 2) = j := ⟨rfl, rfl, rfl⟩
  rw [heq.1, heq.2.1, heq.2.2]; fin_cases i <;> fin_cases j <;>
    simp [kruskalErrAltA_def, kruskalErrAltB_def, kruskalErrPhi_def, Matrix.one_apply]
/-- `(kruskalErrAltA, kruskalErrAltB, kruskalErrPhi)` is a `3`-optimal TCA decomposition of
`stackFrontalSlices (kruskalErrY (𝕜 := ℂ))`. -/
theorem kruskalErrAlt_isOptimalTCADecomp :
    IsOptimalTCADecomp (stackFrontalSlices (kruskalErrY (𝕜 := ℂ))) 3
      kruskalErrAltA kruskalErrAltB kruskalErrPhi :=
  isOptimalTCADecomp_of_tcaReconstruct_eq kruskalErrAlt_tcaReconstruct_eq
/-- `kruskalErrAltA` cannot be obtained from `V = 1` by permuting and scaling columns, since
`kruskalErrAltA.col 0 = ![1, 1, 0]` has two nonzero entries while every column of `1` has one. -/
theorem kruskalErrAlt_not_perm_scale :
    ¬ ∃ (σ : Equiv.Perm (Fin 3)) (α : Fin 3 → ℂ),
      ∀ r : Fin 3, kruskalErrAltA.col (σ r) = α r • (1 : Matrix (Fin 3) (Fin 3) ℂ).col r := by
  rintro ⟨σ, α, h⟩; have h0 := h (σ.symm 0); rw [σ.apply_symm_apply] at h0
  have e0 := congrFun h0 0; have e1 := congrFun h0 1
  simp only [Matrix.col_apply, Pi.smul_apply, smul_eq_mul, kruskalErrAltA_apply,
    Matrix.one_apply] at e0 e1
  rcases (show σ.symm 0 = 0 ∨ σ.symm 0 = 1 ∨ σ.symm 0 = 2 from by
    generalize σ.symm 0 = x; fin_cases x <;> simp) with hs | hs | hs <;> rw [hs] at e0 e1
  · norm_num at e1
  · norm_num at e0
  · norm_num at e0
private lemma kruskalErrPhi_col_ne_zero (b : Fin 3) : kruskalErrPhi.col b ≠ 0 := fun hk ↦
  (one_ne_zero : (1 : ℂ) ≠ 0) (by fin_cases b <;> first
    | simpa [kruskalErrPhi_def] using congrFun hk 0
    | simpa [kruskalErrPhi_def] using congrFun hk 1)
/-- The pure-tensor decomposition `tripleCols 1 kruskalErrS kruskalErrPhi` is not unique in
`PiTensorProduct.IsUniqueTensorRankDecomp`. -/
theorem kruskalErr_not_isUniqueTensorRankDecomp :
    ¬ PiTensorProduct.IsUniqueTensorRankDecomp ℂ
      (fun r : Fin 3 ↦ ⨂ₜ[ℂ] k : Fin 3,
        tripleCols (1 : Matrix (Fin 3) (Fin 3) ℂ) kruskalErrS kruskalErrPhi r k) := by
  intro huniq
  have hnz_alt : ∀ b : Fin 3, tripleCols kruskalErrAltA kruskalErrAltB kruskalErrPhi b ∈
      PiTensorProduct.NonzeroFactors (fun k : Fin 3 ↦ Fin (![3, 3, 2] k) → ℂ) := fun b k hk ↦ by
    fin_cases k
    · change kruskalErrAltA.col b = 0 at hk; fin_cases b <;> exact (one_ne_zero : (1 : ℂ) ≠ 0) (by
        first | simpa [kruskalErrAltA_def] using congrFun hk 0
              | simpa [kruskalErrAltA_def] using congrFun hk 1
              | simpa [kruskalErrAltA_def] using congrFun hk 2)
    · change kruskalErrAltB.col b = 0 at hk
      have h0 := congrFun hk 0; fin_cases b <;> norm_num [kruskalErrAltB_def, kruskalErrS_def] at h0
    · exact kruskalErrPhi_col_ne_zero b hk
  have hsum : ∑ b : Fin 3, (⨂ₜ[ℂ] k : Fin 3,
      tripleCols kruskalErrAltA kruskalErrAltB kruskalErrPhi b k) = ∑ r : Fin 3, (⨂ₜ[ℂ] k : Fin 3,
        tripleCols (1 : Matrix (Fin 3) (Fin 3) ℂ) kruskalErrS kruskalErrPhi r k) := by
    apply (PiTensorProduct.piFunEquiv (R := ℂ) (fun k : Fin 3 ↦ Fin (![3, 3, 2] k))).injective
    have hcoord : ∀ {n : Fin 3 → ℕ} (u : (k : Fin 3) → Fin (n k) → ℂ),
        PiTensorProduct.coordSegreMap ℂ (fun k ↦ Fin (n k)) u = outerProd u := fun u ↦ by
      ext p; rw [PiTensorProduct.coordSegreMap_apply, outerProd_apply]
    simp only [map_sum, PiTensorProduct.piFunEquiv_tprod_eq_coordSegreMap, hcoord,
      ← tcaReconstruct_eq_sum_outerProd_tripleCols, kruskalErrAlt_tcaReconstruct_eq,
      kruskalErr_tcaReconstruct_eq]
  obtain ⟨σ, hσ⟩ := huniq.2 3 (fun b ↦ ⨂ₜ[ℂ] k : Fin 3,
    tripleCols kruskalErrAltA kruskalErrAltB kruskalErrPhi b k) (by simp)
    (fun b ↦ ⟨_, hnz_alt b, rfl⟩) hsum
  have hV_nz : ∀ r : Fin 3, tripleCols (1 : Matrix (Fin 3) (Fin 3) ℂ) kruskalErrS kruskalErrPhi r ∈
      PiTensorProduct.NonzeroFactors (fun k : Fin 3 ↦ Fin (![3, 3, 2] k) → ℂ) := fun r k hk ↦ by
    fin_cases k
    · exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun (show
        (1 : Matrix (Fin 3) (Fin 3) ℂ).col r = 0 from hk) r)
    · have h0 := congrFun (show kruskalErrS.col r = 0 from hk) 0
      fin_cases r <;> norm_num [kruskalErrS_def] at h0
    · exact kruskalErrPhi_col_ne_zero r hk
  choose α hα using fun b ↦
    ((PiTensorProduct.tprod_eq_tprod_iff_segreScaleEquiv (hV_nz (σ b))).mp (hσ b).symm).symm
  refine kruskalErrAlt_not_perm_scale ⟨σ.symm, fun r ↦ α (σ.symm r) 0, fun r ↦ ?_⟩
  have h0 : kruskalErrAltA.col (σ.symm r) =
      α (σ.symm r) 0 • (1 : Matrix (Fin 3) (Fin 3) ℂ).col (σ (σ.symm r)) := (hα (σ.symm r)).2 0
  rwa [σ.apply_symm_apply] at h0
/-- **Counterexample to Eq. (15) and Lemma 3** (`CHAOS_revision_1.tex:219,
253`): every standing and local Section IV hypothesis holds (with `Φ.rank + V.rank + S.rank = 8
≥ 2 * 3 + 2`), yet uniqueness fails via `(kruskalErrAltA, kruskalErrAltB, kruskalErrPhi)` because
`Φ.kRank + V.kRank + S.kRank = 7 < 8`. -/
theorem kruskal_errata_counterexample :
    (∀ j : Fin 2, IsLinearlyConsistent (kruskalErrX (𝕜 := ℝ) j) (kruskalErrY (𝕜 := ℝ) j)) ∧
      IsLinearlyConsistent (hcatSlices (kruskalErrX (𝕜 := ℝ)))
        (hcatSlices (kruskalErrY (𝕜 := ℝ))) ∧
      exactDMD (hcatSlices (kruskalErrX (𝕜 := ℝ))) (hcatSlices (kruskalErrY (𝕜 := ℝ))) =
        kruskalErrOp ∧ (kruskalErrOp (𝕜 := ℂ)).rank = 3 ∧
      (⨆ μ : ℂ, Module.End.eigenspace (kruskalErrOp (𝕜 := ℂ)).mulVecLin μ = ⊤) ∧
      tcaReconstruct (1 : Matrix (Fin 3) (Fin 3) ℂ) kruskalErrS kruskalErrPhi =
        stackFrontalSlices (kruskalErrY (𝕜 := ℂ)) ∧
      cpRank (stackFrontalSlices (kruskalErrY (𝕜 := ℂ))) = 3 ∧
      2 * 3 + 2 ≤ kruskalErrPhi.rank + (1 : Matrix (Fin 3) (Fin 3) ℂ).rank + kruskalErrS.rank ∧
      kruskalErrPhi.kRank = 1 ∧
      kruskalErrPhi.kRank + (1 : Matrix (Fin 3) (Fin 3) ℂ).kRank + kruskalErrS.kRank = 7 ∧
      IsOptimalTCADecomp (stackFrontalSlices (kruskalErrY (𝕜 := ℂ))) 3
        kruskalErrAltA kruskalErrAltB kruskalErrPhi ∧
      tcaReconstruct kruskalErrAltA kruskalErrAltB kruskalErrPhi =
        stackFrontalSlices (kruskalErrY (𝕜 := ℂ)) ∧
      ¬ (∃ (σ : Equiv.Perm (Fin 3)) (α : Fin 3 → ℂ),
        ∀ r : Fin 3, kruskalErrAltA.col (σ r) = α r • (1 : Matrix (Fin 3) (Fin 3) ℂ).col r) :=
  ⟨kruskalErr_isLinearlyConsistent.1, kruskalErr_isLinearlyConsistent.2, kruskalErr_exactDMD_eq,
    kruskalErrOp_eigenbasis.2.2.2, kruskalErrOp_eigenbasis.2.2.1, kruskalErr_tcaReconstruct_eq,
    kruskalErr_cpRank_eq_three.1, kruskalErr_ranks_eq.2.2.2, kruskalErr_kRanks_eq.1,
    kruskalErr_kRanks_eq.2.2.2.1, kruskalErrAlt_isOptimalTCADecomp,
    kruskalErrAlt_tcaReconstruct_eq, kruskalErrAlt_not_perm_scale⟩
end Erratum1Proofs

section Erratum1Repairs
/-- **Sharp repair of Lemma 3** (`CHAOS_revision_1.tex:253`): under multi-trajectory linear
consistency, an Exact DMD eigenvector decomposition `(V, S = dmdTimeMatrix lam m, Φ)` satisfying
`2 * R + 2 ≤ Φ.kRank + V.kRank + S.kRank` has tensor rank `R`, and every `R`-optimal TCA
decomposition `(A', B', C')` of `stackFrontalSlices Y` agrees with `(V, S, Φ)` up to scaling
and permutation of labels. -/
theorem lemma3_repaired_of_kRank {n m q R : ℕ} {X Y : Fin q → Matrix (Fin n) (Fin m) ℂ}
    {V : Matrix (Fin n) (Fin R) ℂ} {lam : Fin R → ℂ} {Φ : Matrix (Fin q) (Fin R) ℂ}
    {z₀ : Fin q → Fin n → ℂ} (hlc : IsLinearlyConsistent (hcatSlices X) (hcatSlices Y))
    (heig : ∀ r : Fin R, exactDMD (hcatSlices X) (hcatSlices Y) *ᵥ V.col r = lam r • V.col r)
    (hz₀ : ∀ j : Fin q, z₀ j = ∑ r : Fin R, Φ j r • V.col r)
    (hXcol : ∀ (j : Fin q) (k : Fin m),
      (X j).col k = ((exactDMD (hcatSlices X) (hcatSlices Y)) ^ k.1) *ᵥ z₀ j)
    (hkr : 2 * R + 2 ≤ Φ.kRank + V.kRank + (dmdTimeMatrix lam m).kRank) :
    let S := dmdTimeMatrix lam m
    tcaReconstruct V S Φ = stackFrontalSlices Y ∧ cpRank (stackFrontalSlices Y) = R ∧
      ∀ (A' : Matrix (Fin n) (Fin R) ℂ) (B' : Matrix (Fin m) (Fin R) ℂ)
        (C' : Matrix (Fin q) (Fin R) ℂ), IsOptimalTCADecomp (stackFrontalSlices Y) R A' B' C' →
        ∃ (σ : Equiv.Perm (Fin R)) (α β γ : Fin R → ℂ), (∀ r, α r * β r * γ r = 1) ∧
          (∀ r, A'.col (σ r) = α r • V.col r) ∧ (∀ r, B'.col (σ r) = β r • S.col r) ∧
          (∀ r, C'.col (σ r) = γ r • Φ.col r) := by
  intro S
  have hrec : tcaReconstruct V S Φ = stackFrontalSlices Y := by
    rw [sub_eq_zero.mp (dmd_multiple_of_isLinearlyConsistent hlc heig hz₀ hXcol),
      tcaReconstruct_def]; dsimp only [S]; rfl
  obtain ⟨hcp, huniq⟩ := tca_uniqueness_of_kRank hrec (by dsimp only [S]; omega)
  exact ⟨hrec, hcp, fun A' B' C' hopt ↦
    let ⟨π, α, β, γ, _, hp, hA, hB, hC⟩ := huniq A' B' C' hopt
    ⟨π, α, β, γ, hp, hA, hB, hC⟩⟩
/-- **Spectral/Vandermonde specialization of repaired Lemma 3**: for sequential trajectories with
`m ≥ R`, linearly independent eigenvectors `V.col`, distinct nonzero eigenvalues `lam`, and
`2 ≤ Φ.kRank`, `V.kRank = R` and `S.kRank = R` automatically, so Kruskal uniqueness holds. -/
theorem lemma3_repaired_of_vandermonde {n m q R : ℕ} (hm : R ≤ m)
    (T : (Fin n → ℂ) → (Fin n → ℂ)) (z₀ : Fin q → Fin n → ℂ)
    {V : Matrix (Fin n) (Fin R) ℂ} {lam : Fin R → ℂ} {Φ : Matrix (Fin q) (Fin R) ℂ}
    (hlc : IsLinearlyConsistent (hcatSlices fun j ↦ snapshotMatrixX T (z₀ j) m)
      (hcatSlices fun j ↦ snapshotMatrixY T (z₀ j) m))
    (heig : ∀ r : Fin R, exactDMD (hcatSlices fun j ↦ snapshotMatrixX T (z₀ j) m)
      (hcatSlices fun j ↦ snapshotMatrixY T (z₀ j) m) *ᵥ V.col r = lam r • V.col r)
    (hz₀ : ∀ j : Fin q, z₀ j = ∑ r : Fin R, Φ j r • V.col r) (hV_li : LinearIndependent ℂ V.col)
    (hlam_inj : Function.Injective lam) (hlam_nz : ∀ r : Fin R, lam r ≠ 0)
    (hPhi_kr : 2 ≤ Φ.kRank) :
    let Y := fun j ↦ snapshotMatrixY T (z₀ j) m; let S := dmdTimeMatrix lam m
    tcaReconstruct V S Φ = stackFrontalSlices Y ∧ cpRank (stackFrontalSlices Y) = R ∧
      ∀ (A' : Matrix (Fin n) (Fin R) ℂ) (B' : Matrix (Fin m) (Fin R) ℂ)
        (C' : Matrix (Fin q) (Fin R) ℂ), IsOptimalTCADecomp (stackFrontalSlices Y) R A' B' C' →
        ∃ (σ : Equiv.Perm (Fin R)) (α β γ : Fin R → ℂ), (∀ r, α r * β r * γ r = 1) ∧
          (∀ r, A'.col (σ r) = α r • V.col r) ∧ (∀ r, B'.col (σ r) = β r • S.col r) ∧
          (∀ r, C'.col (σ r) = γ r • Φ.col r) := by
  have hVk : V.kRank = R := by
    simpa [Fintype.card_fin] using (kRank_eq_card_iff_linearIndependent (A := V)).mpr hV_li
  have hSk : (dmdTimeMatrix lam m).kRank = R :=
    dmdTimeMatrix_def (lam := lam) (m := m) ▸ kRank_vandermonde_pow hm hlam_inj hlam_nz
  exact lemma3_repaired_of_kRank hlc heig hz₀ (fun j k ↦ snapshotMatrixX_col_eq_pow_mulVec_of_mul_eq
    ((isLinearlyConsistent_hcatSlices_iff_exactDMD_mul_eq _ _).mp hlc j) k) (by omega)
/-- Positive witness for repaired Lemma 3: on `kruskalErrOp = diagonal ![1, 2, 3]`, changing the
two initial states to `![1, 0, 1]` and `![0, 1, 1]` yields `Φ.kRank = 2`, exact DMD recovery of
`kruskalErrOp`, `cpRank = 3`, and uniqueness of every `3`-optimal TCA decomposition. -/
theorem kruskalRepair_uniqueness :
    let z₀ : Fin 2 → Fin 3 → ℂ := fun j ↦ if j = 0 then ![1, 0, 1] else ![0, 1, 1]
    let X := fun j ↦ snapshotMatrixX (kruskalErrOp (𝕜 := ℂ) *ᵥ ·) (z₀ j) 3
    let Y := fun j ↦ snapshotMatrixY (kruskalErrOp (𝕜 := ℂ) *ᵥ ·) (z₀ j) 3
    let Φ : Matrix (Fin 2) (Fin 3) ℂ := Matrix.of ![![1, 0, 1], ![0, 1, 1]]
    IsLinearlyConsistent (hcatSlices X) (hcatSlices Y) ∧
      exactDMD (hcatSlices X) (hcatSlices Y) = kruskalErrOp ∧
      Φ.kRank = 2 ∧ cpRank (stackFrontalSlices Y) = 3 ∧
      ∀ (A' : Matrix (Fin 3) (Fin 3) ℂ) (B' : Matrix (Fin 3) (Fin 3) ℂ)
        (C' : Matrix (Fin 2) (Fin 3) ℂ), IsOptimalTCADecomp (stackFrontalSlices Y) 3 A' B' C' →
        ∃ (σ : Equiv.Perm (Fin 3)) (α β γ : Fin 3 → ℂ), (∀ r, α r * β r * γ r = 1) ∧
          (∀ r, A'.col (σ r) = α r • (1 : Matrix (Fin 3) (Fin 3) ℂ).col r) ∧
          (∀ r, B'.col (σ r) = β r • kruskalErrS.col r) ∧ (∀ r, C'.col (σ r) = γ r • Φ.col r) := by
  intro z₀ X Y Φ
  have hlc : IsLinearlyConsistent (hcatSlices X) (hcatSlices Y) :=
    isLinearlyConsistent_of_eq_mul (A := kruskalErrOp) (by
      rw [mul_hcatSlices]; congr 1; funext j; exact snapshotMatrixY_eq_mul_snapshotMatrixX _ _ 3)
  have hInj : Function.Injective (hcatSlices X).vecMul := fun x y hxy ↦ by
    have h00 : x 0 + x 2 = y 0 + y 2 := by simpa [X, z₀, Matrix.vecMul, dotProduct,
      Fin.sum_univ_three, kruskalErrOp_def] using congrFun hxy (0, 0)
    have h10 : x 1 + x 2 = y 1 + y 2 := by simpa [X, z₀, Matrix.vecMul, dotProduct,
      Fin.sum_univ_three, kruskalErrOp_def] using congrFun hxy (1, 0)
    have h01 : x 0 + x 2 * 3 = y 0 + y 2 * 3 := by
      simpa [X, z₀, Matrix.vecMul, dotProduct, Fin.sum_univ_three, kruskalErrOp_def,
        Matrix.mulVec] using congrFun hxy (0, 1)
    have hx2 : x 2 = y 2 := sub_eq_zero.mp ((mul_eq_zero.mp (by
      linear_combination h01 - h00 : (2 : ℂ) * (x 2 - y 2) = 0)).resolve_left two_ne_zero)
    have hx0 : x 0 = y 0 := by linear_combination h00 - hx2
    have hx1 : x 1 = y 1 := by linear_combination h10 - hx2
    ext i; fin_cases i <;> simp [hx0, hx1, hx2]
  have hexact : exactDMD (hcatSlices X) (hcatSlices Y) = kruskalErrOp :=
    exactDMD_eq_of_vecMul_injective (by
      rw [mul_hcatSlices]; congr 1; funext j; exact snapshotMatrixY_eq_mul_snapshotMatrixX _ _ 3)
      hInj
  have hPhi_ge : 2 ≤ Φ.kRank := (two_le_kRank_iff (by simp)).mpr
    ⟨fun r h0 ↦ by fin_cases r <;> exact (one_ne_zero : (1 : ℂ) ≠ 0) (by
        first | simpa [Φ] using congrFun h0 0 | simpa [Φ] using congrFun h0 1),
     fun a b hab hmem ↦ by
      rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
      have e0 := congrFun hc 0; have e1 := congrFun hc 1
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | simp_all [Φ]⟩
  have hcol : (1 : Matrix (Fin 3) (Fin 3) ℂ).col = fun r ↦ Pi.single r 1 := by
    ext r i; simp [Matrix.one_apply, Pi.single_apply, eq_comm]
  have heig : ∀ r : Fin 3, exactDMD (hcatSlices X) (hcatSlices Y) *ᵥ
      (1 : Matrix (Fin 3) (Fin 3) ℂ).col r =
      (![1, 2, 3] : Fin 3 → ℂ) r • (1 : Matrix (Fin 3) (Fin 3) ℂ).col r := fun r ↦ by
    rw [hexact, hcol]; exact diagonal_mulVec_single_one (![1, 2, 3] : Fin 3 → ℂ) r
  have hlem := lemma3_repaired_of_vandermonde (m := 3) (R := 3) le_rfl (kruskalErrOp *ᵥ ·) z₀
    (V := (1 : Matrix (Fin 3) (Fin 3) ℂ)) (lam := ![1, 2, 3]) (Φ := Φ) hlc heig
    (fun j ↦ by fin_cases j <;> ext i <;> fin_cases i <;> simp [z₀, Φ, Fin.sum_univ_three])
    (hcol ▸ linearIndependent_single_one) (fun a b h ↦ by
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by norm_num))
    (fun r ↦ by fin_cases r <;> norm_num) hPhi_ge
  exact ⟨hlc, hexact, le_antisymm (Φ.kRank_le_rank.trans (by simpa using Φ.rank_le_card_height))
    hPhi_ge, hlem.2.1, hlem.2.2⟩
end Erratum1Repairs

/-! ### 2. Erratum 2: Eq. (8) with `R = rank(\tilde{A})` -/

section Erratum2Defs
/-- Diagonal operator `diag(2, 0)` on `𝕜²` for the `2 × 2` sequential counterexample. -/
def firstColErrOp {𝕜 : Type*} [Semiring 𝕜] : Matrix (Fin 2) (Fin 2) 𝕜 := diagonal ![2, 0]
theorem firstColErrOp_def {𝕜 : Type*} [Semiring 𝕜] :
    (firstColErrOp : Matrix (Fin 2) (Fin 2) 𝕜) = diagonal ![2, 0] := rfl
@[simp, grind =] theorem firstColErrOp_apply {𝕜 : Type*} [Semiring 𝕜] (i j : Fin 2) :
    (firstColErrOp : Matrix (Fin 2) (Fin 2) 𝕜) i j =
      if i = j then (![2, 0] : Fin 2 → 𝕜) i else 0 := Matrix.diagonal_apply ![2, 0] i j
/-- Initial state `z₀ = ![1, 1]` outside `range(firstColErrOp)`. -/
def firstColErrInit {𝕜 : Type*} [Semiring 𝕜] : Fin 2 → 𝕜 := ![1, 1]
theorem firstColErrInit_def {𝕜 : Type*} [Semiring 𝕜] :
    (firstColErrInit : Fin 2 → 𝕜) = ![1, 1] := rfl
@[simp, grind =] theorem firstColErrInit_apply {𝕜 : Type*} [Semiring 𝕜] (i : Fin 2) :
    (firstColErrInit : Fin 2 → 𝕜) i = (![1, 1] : Fin 2 → 𝕜) i := rfl
/-- `2 × 2` sequential snapshot matrix `X = snapshotMatrixX (firstColErrOp *ᵥ ·) ![1, 1] 2`. -/
def firstColErrX {𝕜 : Type*} [Semiring 𝕜] : Matrix (Fin 2) (Fin 2) 𝕜 :=
  snapshotMatrixX (firstColErrOp *ᵥ ·) firstColErrInit 2
theorem firstColErrX_def {𝕜 : Type*} [Semiring 𝕜] :
    (firstColErrX : Matrix (Fin 2) (Fin 2) 𝕜) =
      snapshotMatrixX (firstColErrOp *ᵥ ·) firstColErrInit 2 := rfl
@[simp, grind =] theorem firstColErrX_apply {𝕜 : Type*} [Semiring 𝕜] (i k : Fin 2) :
    (firstColErrX : Matrix (Fin 2) (Fin 2) 𝕜) i k =
      snapshotSeq (firstColErrOp *ᵥ ·) firstColErrInit k.1 i := rfl
/-- `2 × 2` shifted snapshot matrix `Y = snapshotMatrixY (firstColErrOp *ᵥ ·) ![1, 1] 2`. -/
def firstColErrY {𝕜 : Type*} [Semiring 𝕜] : Matrix (Fin 2) (Fin 2) 𝕜 :=
  snapshotMatrixY (firstColErrOp *ᵥ ·) firstColErrInit 2
theorem firstColErrY_def {𝕜 : Type*} [Semiring 𝕜] :
    (firstColErrY : Matrix (Fin 2) (Fin 2) 𝕜) =
      snapshotMatrixY (firstColErrOp *ᵥ ·) firstColErrInit 2 := rfl
@[simp, grind =] theorem firstColErrY_apply {𝕜 : Type*} [Semiring 𝕜] (i k : Fin 2) :
    (firstColErrY : Matrix (Fin 2) (Fin 2) 𝕜) i k =
      snapshotSeq (firstColErrOp *ᵥ ·) firstColErrInit (k.1 + 1) i := rfl
end Erratum2Defs

section Erratum2Proofs
/-- Explicit entries `firstColErrX = [[1, 2], [1, 0]]` and `firstColErrY = [[2, 4], [0, 0]]`. -/
theorem firstColErr_matrices_eq {𝕜 : Type*} [Semiring 𝕜] :
    (firstColErrX : Matrix (Fin 2) (Fin 2) 𝕜) = Matrix.of ![![1, 2], ![1, 0]] ∧
      (firstColErrY : Matrix (Fin 2) (Fin 2) 𝕜) = Matrix.of ![![2, 4], ![0, 0]] := by
  refine ⟨?_, ?_⟩ <;> (ext i k; fin_cases i <;> fin_cases k <;>
    simp [firstColErrOp_def, firstColErrInit_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two])
  norm_num
/-- `firstColErrX` is invertible (`det = -2 ≠ 0`) over any `[RCLike 𝕜]`. -/
theorem firstColErrX_isUnit {𝕜 : Type*} [RCLike 𝕜] : IsUnit (firstColErrX (𝕜 := 𝕜)) := by
  rw [Matrix.isUnit_iff_isUnit_det, firstColErr_matrices_eq.1, Matrix.det_fin_two]; norm_num
private lemma firstColErrX_rank {𝕜 : Type*} [RCLike 𝕜] : (firstColErrX (𝕜 := 𝕜)).rank = 2 := by
  refine le_antisymm (by simpa using (firstColErrX (𝕜 := 𝕜)).rank_le_card_height) ?_
  calc 2 = (1 : Matrix (Fin 2) (Fin 2) 𝕜).rank := by simp
    _ = ((firstColErrX (𝕜 := 𝕜)) * (firstColErrX (𝕜 := 𝕜))⁻¹).rank := by
        rw [(firstColErrX (𝕜 := 𝕜)).mul_nonsing_inv
          ((Matrix.isUnit_iff_isUnit_det _).mp firstColErrX_isUnit)]
    _ ≤ (firstColErrX (𝕜 := 𝕜)).rank := Matrix.rank_mul_le_left _ _
/-- `(firstColErrX, firstColErrY)` is linearly consistent over `[RCLike 𝕜]`. -/
theorem firstColErr_isLinearlyConsistent {𝕜 : Type*} [RCLike 𝕜] :
    IsLinearlyConsistent (firstColErrX (𝕜 := 𝕜)) (firstColErrY (𝕜 := 𝕜)) :=
  isLinearlyConsistent_of_eq_mul (snapshotMatrixY_eq_mul_snapshotMatrixX _ _ 2)
/-- Exact DMD recovers `firstColErrOp = diagonal ![2, 0]` on `(firstColErrX, firstColErrY)`. -/
theorem firstColErr_exactDMD_eq {𝕜 : Type*} [RCLike 𝕜] :
    exactDMD (firstColErrX (𝕜 := 𝕜)) (firstColErrY (𝕜 := 𝕜)) = firstColErrOp := by
  rw [exactDMD_def, firstColErrY_def, snapshotMatrixY_eq_mul_snapshotMatrixX, ← firstColErrX_def,
    Matrix.IsUnit.pinv_eq_inv firstColErrX_isUnit, Matrix.mul_assoc, (firstColErrX
      (𝕜 := 𝕜)).mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det _).mp firstColErrX_isUnit),
    Matrix.mul_one]
/-- `exactDMD firstColErrX firstColErrY` is diagonalizable over `[RCLike 𝕜]` with full
eigenvector basis `Pi.single r 1` (`r : Fin 2`). -/
theorem firstColErr_eigenspace_top {𝕜 : Type*} [RCLike 𝕜] :
    ⨆ μ : 𝕜, Module.End.eigenspace
      (exactDMD (firstColErrX (𝕜 := 𝕜)) (firstColErrY (𝕜 := 𝕜))).mulVecLin μ = ⊤ :=
  firstColErr_exactDMD_eq (𝕜 := 𝕜) ▸ iSup_eigenspace_eq_top_of_full linearIndependent_single_one
    (diagonal_mulVec_single_one (![2, 0] : Fin 2 → 𝕜))
/-- Both `exactDMD firstColErrX firstColErrY` and `reducedDMD Q firstColErrY V σ` (for any reduced
SVD of `firstColErrX`) have rank `1` over `[RCLike 𝕜]`. -/
theorem firstColErr_ranks {𝕜 : Type*} [RCLike 𝕜] :
    (exactDMD (firstColErrX (𝕜 := 𝕜)) (firstColErrY (𝕜 := 𝕜))).rank = 1 ∧
      ∀ {r : ℕ} {Q : Matrix (Fin 2) (Fin r) 𝕜} {σ : Fin r → ℝ} {V : Matrix (Fin 2) (Fin r) 𝕜},
        IsReducedSVD (firstColErrX (𝕜 := 𝕜)) r Q σ V →
        r = 2 ∧ (reducedDMD Q (firstColErrY (𝕜 := 𝕜)) V σ).rank = 1 := by
  have hrankA : (exactDMD (firstColErrX (𝕜 := 𝕜)) (firstColErrY (𝕜 := 𝕜))).rank = 1 := by
    rw [firstColErr_exactDMD_eq, firstColErrOp_def, Matrix.rank_diagonal]
    simp [show ∀ i : Fin 2, (![2, 0] : Fin 2 → 𝕜) i ≠ 0 ↔ i = 0 from fun i ↦ by
      fin_cases i <;> simp]
  exact ⟨hrankA, fun {r Q σ V} hSVD ↦ ⟨hSVD.rank_eq.symm.trans firstColErrX_rank, by
    rw [rank_reducedDMD_eq_of_diagonalizable hSVD firstColErr_eigenspace_top, hrankA]⟩⟩
/-- Existence of a rank-`2` reduced SVD of `firstColErrX` over `ℝ` and `ℂ` with `reducedDMD` rank
`1`. -/
theorem firstColErr_exists_isReducedSVD :
    (∃ Q σ V, IsReducedSVD (firstColErrX (𝕜 := ℝ)) 2 Q σ V ∧
      (reducedDMD Q (firstColErrY (𝕜 := ℝ)) V σ).rank = 1) ∧
    (∃ Q σ V, IsReducedSVD (firstColErrX (𝕜 := ℂ)) 2 Q σ V ∧
      (reducedDMD Q (firstColErrY (𝕜 := ℂ)) V σ).rank = 1) := by
  have hXmap : (firstColErrX (𝕜 := ℝ)).map Complex.ofReal = firstColErrX (𝕜 := ℂ) := by
    ext i k; fin_cases i <;> fin_cases k <;>
      simp [firstColErrOp_def, firstColErrInit_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  obtain ⟨⟨Q, σ, V, hSVD⟩, ⟨QC, σC, VC, hSVDC⟩⟩ :=
    exists_isReducedSVD_real_complex hXmap (firstColErrX_rank (𝕜 := ℝ))
  exact ⟨⟨Q, σ, V, hSVD, (firstColErr_ranks.2 hSVD).2⟩,
    ⟨QC, σC, VC, hSVDC, (firstColErr_ranks.2 hSVDC).2⟩⟩
/-- The initial state `firstColErrX.col 0 = ![1, 1]` lies outside
`LinearMap.range (exactDMD firstColErrX firstColErrY).mulVecLin`. -/
theorem firstColErr_col_zero_notMem_range {𝕜 : Type*} [RCLike 𝕜] :
    (firstColErrX (𝕜 := 𝕜)).col 0 ∉
      LinearMap.range (exactDMD (firstColErrX (𝕜 := 𝕜)) (firstColErrY (𝕜 := 𝕜))).mulVecLin := by
  rw [firstColErr_exactDMD_eq]; rintro ⟨u, hu⟩; have h1 := congrFun hu 1
  simp only [Matrix.mulVecLin_apply, Matrix.col_apply, firstColErrOp_def, Matrix.mulVec_diagonal,
    Matrix.cons_val_one, Matrix.cons_val_zero, firstColErr_matrices_eq.1, Matrix.of_apply] at h1
  norm_num at h1
/-- No `R = 1` eigenvector expansion (Eq. (8) with `R = rank(\tilde{A}) = 1`)
can represent `firstColErrX.col 0`. -/
theorem firstColErr_not_exists_rank_one_eigensum :
    ¬ ∃ (v : Fin 1 → Fin 2 → ℂ) (lam φ₀ : Fin 1 → ℂ),
      (∀ r : Fin 1,
        exactDMD (firstColErrX (𝕜 := ℂ)) (firstColErrY (𝕜 := ℂ)) *ᵥ v r = lam r • v r) ∧
      (firstColErrX (𝕜 := ℂ)).col 0 = ∑ r : Fin 1, φ₀ r • v r := by
  rintro ⟨v, lam, φ₀, heig, hx₀⟩
  have hx₀' : (firstColErrX (𝕜 := ℂ)).col 0 = φ₀ 0 • v 0 := by simpa using hx₀
  have hAx0 : exactDMD (firstColErrX (𝕜 := ℂ)) (firstColErrY (𝕜 := ℂ)) *ᵥ
      (firstColErrX (𝕜 := ℂ)).col 0 = lam 0 • (firstColErrX (𝕜 := ℂ)).col 0 := by
    conv_lhs => rw [hx₀']; rw [Matrix.mulVec_smul, heig 0, smul_comm (φ₀ 0) (lam 0), ← hx₀']
  rw [firstColErr_exactDMD_eq, firstColErr_matrices_eq.1] at hAx0
  have h0 := congrFun hAx0 0; have h1 := congrFun hAx0 1
  simp only [Matrix.col_apply, firstColErrOp_def, Matrix.mulVec_diagonal, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Pi.smul_apply, smul_eq_mul, mul_one] at h0 h1
  exact (by norm_num : (2 : ℂ) ≠ 0) (h0.trans h1.symm)
/-- **Counterexample to Eq. (8)** (`CHAOS_revision_1.tex:145`): on the
`2 × 2` sequential trajectory `(firstColErrX, firstColErrY)`, `firstColErrX` is invertible (hence
linearly consistent), `exactDMD firstColErrX firstColErrY = diagonal ![2, 0]` is diagonalizable
with `A.rank = 1` and `reducedDMD.rank = 1`, yet `firstColErrX.col 0 ∉ range(A)` and admits no
`R = 1` eigenvector expansion. -/
theorem first_col_errata_counterexample :
    IsUnit (firstColErrX (𝕜 := ℂ)) ∧
      IsLinearlyConsistent (firstColErrX (𝕜 := ℂ)) (firstColErrY (𝕜 := ℂ)) ∧
      exactDMD (firstColErrX (𝕜 := ℂ)) (firstColErrY (𝕜 := ℂ)) = firstColErrOp ∧
      (⨆ μ : ℂ, Module.End.eigenspace
        (exactDMD (firstColErrX (𝕜 := ℂ)) (firstColErrY (𝕜 := ℂ))).mulVecLin μ = ⊤) ∧
      (exactDMD (firstColErrX (𝕜 := ℂ)) (firstColErrY (𝕜 := ℂ))).rank = 1 ∧
      (∃ Q σ V, IsReducedSVD (firstColErrX (𝕜 := ℂ)) 2 Q σ V ∧
        (reducedDMD Q (firstColErrY (𝕜 := ℂ)) V σ).rank = 1) ∧
      (firstColErrX (𝕜 := ℂ)).col 0 ∉
        LinearMap.range (exactDMD (firstColErrX (𝕜 := ℂ)) (firstColErrY (𝕜 := ℂ))).mulVecLin ∧
      ¬ ∃ (v : Fin 1 → Fin 2 → ℂ) (lam φ₀ : Fin 1 → ℂ),
        (∀ r : Fin 1,
          exactDMD (firstColErrX (𝕜 := ℂ)) (firstColErrY (𝕜 := ℂ)) *ᵥ v r = lam r • v r) ∧
        (firstColErrX (𝕜 := ℂ)).col 0 = ∑ r : Fin 1, φ₀ r • v r :=
  ⟨firstColErrX_isUnit, firstColErr_isLinearlyConsistent, firstColErr_exactDMD_eq,
    firstColErr_eigenspace_top, firstColErr_ranks.1, firstColErr_exists_isReducedSVD.2,
    firstColErr_col_zero_notMem_range, firstColErr_not_exists_rank_one_eigensum⟩
end Erratum2Proofs

section Erratum2Repairs
private noncomputable def basisOfEigenPartition {n R k : ℕ} {v : Fin R → Fin n → ℂ}
    {w : Fin k → Fin n → ℂ} (hRk : R + k = n) (hli : LinearIndependent ℂ (Sum.elim v w)) :
    Module.Basis (Fin R ⊕ Fin k) ℂ (Fin n → ℂ) :=
  Module.Basis.mk hli <| le_of_eq <| Eq.symm <| Submodule.eq_top_of_finrank_eq <| by
    rw [finrank_span_eq_card hli, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, hRk,
      Module.finrank_pi, Fintype.card_fin]
private lemma sum_repr_eigenPartition {n R k : ℕ} {v : Fin R → Fin n → ℂ}
    {w : Fin k → Fin n → ℂ} (hRk : R + k = n) (hli : LinearIndependent ℂ (Sum.elim v w))
    (x : Fin n → ℂ) :
    x = (∑ r : Fin R, (basisOfEigenPartition hRk hli).repr x (Sum.inl r) • v r) +
      ∑ j : Fin k, (basisOfEigenPartition hRk hli).repr x (Sum.inr j) • w j := by
  simpa only [basisOfEigenPartition, Module.Basis.coe_mk, Sum.elim_inl, Sum.elim_inr] using
    ((basisOfEigenPartition hRk hli).sum_repr x).symm.trans (Fintype.sum_sum_type _)
private lemma pow_mulVec_eigenPartition {n R k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {v : Fin R → Fin n → ℂ} {lam : Fin R → ℂ} {w : Fin k → Fin n → ℂ}
    (hRk : R + k = n) (hli : LinearIndependent ℂ (Sum.elim v w))
    (hv : ∀ r, A *ᵥ v r = lam r • v r) (hw : ∀ j, A *ᵥ w j = 0)
    (x₀ : Fin n → ℂ) {s : ℕ} (hs : 0 < s) : (A ^ s) *ᵥ x₀ =
      ∑ r : Fin R, (lam r ^ s * (basisOfEigenPartition hRk hli).repr x₀ (Sum.inl r)) • v r := by
  have hpow : ∀ {r : Fin R} {t : ℕ}, (A ^ t) *ᵥ v r = (lam r ^ t) • v r := fun {r t} ↦ by
    induction t with | zero => simp | succ t ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv r, smul_smul, ← pow_succ]
  have hw_pow : ∀ {j : Fin k}, (A ^ s) *ᵥ w j = 0 := fun {j} ↦ by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
    rw [pow_succ, ← Matrix.mulVec_mulVec, hw j, Matrix.mulVec_zero]
  conv_lhs => rw [sum_repr_eigenPartition hRk hli x₀, Matrix.mulVec_add, Matrix.mulVec_sum,
    Matrix.mulVec_sum]
  rw [show (∑ j : Fin k, (A ^ s) *ᵥ
      ((basisOfEigenPartition hRk hli).repr x₀ (Sum.inr j) • w j)) = 0 from
    Finset.sum_eq_zero fun j _ ↦ by rw [Matrix.mulVec_smul, hw_pow, smul_zero], add_zero]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [Matrix.mulVec_smul, hpow, smul_smul, mul_comm]
private lemma linearIndependent_single_split :
    LinearIndependent ℂ (Sum.elim (fun _ : Fin 1 ↦ (Pi.single 0 1 : Fin 2 → ℂ))
      (fun _ : Fin 1 ↦ (Pi.single 1 1 : Fin 2 → ℂ))) := by
  let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 := ⟨fun x ↦ match x with | Sum.inl _ => 0 | Sum.inr _ => 1,
    fun i ↦ if i = 0 then Sum.inl 0 else Sum.inr 0,
    fun x ↦ by rcases x with x | x <;> fin_cases x <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
  have hcomp : Sum.elim (fun _ : Fin 1 ↦ (Pi.single 0 1 : Fin 2 → ℂ))
      (fun _ : Fin 1 ↦ (Pi.single 1 1 : Fin 2 → ℂ)) =
      (fun i : Fin 2 ↦ (Pi.single i 1 : Fin 2 → ℂ)) ∘ e := by
    ext x i; rcases x with x | x <;> fin_cases x <;> fin_cases i <;> simp [e]
  rw [hcomp]; exact linearIndependent_single_one.comp e e.injective
private lemma firstColErr_hv (_ : Fin 1) : (firstColErrOp (𝕜 := ℂ)) *ᵥ
    (Pi.single 0 1 : Fin 2 → ℂ) = (![2] : Fin 1 → ℂ) 0 • (Pi.single 0 1 : Fin 2 → ℂ) := by
  ext i; fin_cases i <;> simp [firstColErrOp_def, Matrix.mulVec_diagonal]
private lemma firstColErr_hw (_ : Fin 1) :
    (firstColErrOp (𝕜 := ℂ)) *ᵥ (Pi.single 1 1 : Fin 2 → ℂ) = 0 := by
  ext i; fin_cases i <;> simp [firstColErrOp_def, Matrix.mulVec_diagonal]
/-- **Necessary and sufficient range characterization for Eq. (8)**:
when `A : Matrix (Fin n) (Fin n) ℂ` has a full eigenbasis partitioned into `R` nonzero-eigenvalue
modes `(v, lam)` and `k` kernel modes `w` (`R + k = n`), `A.rank = R`, `range(A) = span(v)`, and
`x₀` lies in `Submodule.span ℂ (Set.range v)` if and only if `x₀ ∈ LinearMap.range A.mulVecLin`. -/
theorem mem_range_mulVecLin_iff_exists_eigensum {n R k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {v : Fin R → Fin n → ℂ} {lam : Fin R → ℂ} {w : Fin k → Fin n → ℂ} (hRk : R + k = n)
    (hli : LinearIndependent ℂ (Sum.elim v w)) (hv : ∀ r, A *ᵥ v r = lam r • v r)
    (hlam : ∀ r, lam r ≠ 0) (hw : ∀ j, A *ᵥ w j = 0) :
    A.rank = R ∧ LinearMap.range A.mulVecLin = Submodule.span ℂ (Set.range v) ∧
      ∀ x₀ : Fin n → ℂ,
        (x₀ ∈ LinearMap.range A.mulVecLin ↔ ∃ φ₀ : Fin R → ℂ, x₀ = ∑ r : Fin R, φ₀ r • v r) := by
  have hrange : LinearMap.range A.mulVecLin = Submodule.span ℂ (Set.range v) := by
    refine le_antisymm ?_ (Submodule.span_le.mpr fun _ ⟨r, hr⟩ ↦ SetLike.mem_coe.mpr
      ⟨(lam r)⁻¹ • v r, by rw [← hr, Matrix.mulVecLin_apply, Matrix.mulVec_smul, hv r, smul_smul,
        inv_mul_cancel₀ (hlam r), one_smul]⟩)
    rintro _ ⟨x, rfl⟩; rw [Matrix.mulVecLin_apply, ← pow_one A,
      pow_mulVec_eigenPartition hRk hli hv hw x zero_lt_one]
    exact Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  have hli_v : LinearIndependent ℂ v := hli.comp Sum.inl Sum.inl_injective
  refine ⟨by rw [Matrix.rank, hrange, finrank_span_eq_card hli_v, Fintype.card_fin], hrange,
    fun x₀ ↦ by rw [hrange]; exact
      ⟨fun hx₀ ↦ let ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hx₀; ⟨c, hc.symm⟩,
       fun ⟨φ₀, hx₀⟩ ↦ hx₀ ▸ Submodule.sum_mem _ fun r _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)⟩⟩
/-- **Sharp repair of Eq. (8) under `x₀ ∈ LinearMap.range A.mulVecLin`**:
for a diagonalizable operator `A` of rank `R` partitioned into `R` nonzero-eigenvalue modes
`(v, lam)` and `k` kernel modes `w` (`R + k = n`), whenever `x₀ ∈ LinearMap.range A.mulVecLin`,
Eqs. (8), (9) (for every `t : Fin m`),
(10), and (11) all hold at rank `R`. -/
theorem first_col_repaired_of_mem_range {n m R k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {X Y : Matrix (Fin n) (Fin m) ℂ} {v : Fin R → Fin n → ℂ} {lam : Fin R → ℂ}
    {w : Fin k → Fin n → ℂ} (hRk : R + k = n) (hli : LinearIndependent ℂ (Sum.elim v w))
    (hv : ∀ r, A *ᵥ v r = lam r • v r) (hlam : ∀ r, lam r ≠ 0) (hw : ∀ j, A *ᵥ w j = 0)
    {x₀ : Fin n → ℂ} (hx₀_range : x₀ ∈ LinearMap.range A.mulVecLin)
    (hXcol : ∀ t : Fin m, X.col t = (A ^ t.1) *ᵥ x₀) (hY : Y = A * X) :
    A.rank = R ∧ ∃ φ₀ : Fin R → ℂ, x₀ = ∑ r : Fin R, φ₀ r • v r ∧
      (∀ t : Fin m, X.col t = ∑ r : Fin R, (lam r ^ t.1 * φ₀ r) • v r) ∧
      (∀ t : Fin m, (A * X).col t = ∑ r : Fin R, (lam r ^ (t.1 + 1) * φ₀ r) • v r) ∧
      Y = ∑ r : Fin R, Matrix.vecMulVec (φ₀ r • v r) ((dmdTimeMatrix lam m).col r) := by
  obtain ⟨hrank, -, hiff⟩ := mem_range_mulVecLin_iff_exists_eigensum hRk hli hv hlam hw
  obtain ⟨φ₀, hx₀⟩ := (hiff x₀).mp hx₀_range
  exact ⟨hrank, φ₀, hx₀, fun t ↦ snapshot_col_eq_sum_pow_smul hv hx₀ hXcol t,
    fun t ↦ mul_snapshot_col_eq_sum_pow_succ_smul hv hx₀ hXcol t,
    dmd_single_eq_sum_vecMulVec hv hx₀ hXcol hY⟩
/-- **Unconditional kernel-decoupled repair of Eq. (8) and Eq.
(11)**: for an arbitrary initial vector `x₀ : Fin n → ℂ` (even outside
`LinearMap.range A.mulVecLin`), `x₀` expands over all `n = R + k` eigenvectors `(v, w)`,
the `R` nonzero modes `(v, lam)` already represent `X.col t` for all `0 < t.1`, and `Y = A * X`
admits the exact rank-`R` DMD decomposition `dmd_single_eq_sum_of_eigenbasis`. -/
theorem dmd_single_kernel_decoupled_repair {n m R k : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    {X Y : Matrix (Fin n) (Fin m) ℂ} {v : Fin R → Fin n → ℂ} {lam : Fin R → ℂ}
    {w : Fin k → Fin n → ℂ} (hRk : R + k = n) (hli : LinearIndependent ℂ (Sum.elim v w))
    (hv : ∀ r, A *ᵥ v r = lam r • v r) (hlam : ∀ r, lam r ≠ 0) (hw : ∀ j, A *ᵥ w j = 0)
    (x₀ : Fin n → ℂ) (hXcol : ∀ t : Fin m, X.col t = (A ^ t.1) *ᵥ x₀) (hY : Y = A * X) :
    A.rank = R ∧ ∃ (φ₀ : Fin R → ℂ) (ψ₀ : Fin k → ℂ),
      x₀ = (∑ r : Fin R, φ₀ r • v r) + ∑ j : Fin k, ψ₀ j • w j ∧
      (∀ t : Fin m, 0 < t.1 → X.col t = ∑ r : Fin R, (lam r ^ t.1 * φ₀ r) • v r) ∧
      (∀ t : Fin m, (A * X).col t = ∑ r : Fin R, (lam r ^ (t.1 + 1) * φ₀ r) • v r) ∧
      Y = ∑ r : Fin R, Matrix.vecMulVec (φ₀ r • v r) ((dmdTimeMatrix lam m).col r) := by
  let φ₀ : Fin R → ℂ := fun r ↦ (basisOfEigenPartition hRk hli).repr x₀ (Sum.inl r)
  let ψ₀ : Fin k → ℂ := fun j ↦ (basisOfEigenPartition hRk hli).repr x₀ (Sum.inr j)
  have hXt : ∀ t : Fin m, 0 < t.1 → X.col t = ∑ r : Fin R, (lam r ^ t.1 * φ₀ r) • v r :=
    fun t ht ↦ hXcol t ▸ pow_mulVec_eigenPartition hRk hli hv hw x₀ ht
  have hAXt : ∀ t : Fin m, (A * X).col t = ∑ r : Fin R, (lam r ^ (t.1 + 1) * φ₀ r) • v r :=
    fun t ↦ by change A *ᵥ X.col t = _; rw [hXcol t, Matrix.mulVec_mulVec, ← pow_succ']
               exact pow_mulVec_eigenPartition hRk hli hv hw x₀ (Nat.succ_pos t.1)
  obtain ⟨hrank, _, _, _⟩ := dmd_single_eq_sum_of_eigenbasis hRk hli hv hlam hw x₀ hXcol hY
  refine ⟨hrank, φ₀, ψ₀, sum_repr_eigenPartition hRk hli x₀, hXt, hAXt, ?_⟩
  ext i t; have ht := congrFun (hAXt t) i; rw [← hY] at ht
  simp only [Matrix.col_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.sum_apply, Matrix.vecMulVec_apply, dmdTimeMatrix_apply] at ht ⊢
  rw [ht]; exact Finset.sum_congr rfl fun r _ ↦ by ring
/-- Positive witness for repaired Eq. (8): on `firstColErrOp` with
`z₀' = ![1, 0] ∈ range(A)`, Eqs. (8), (9),
(10), and (11) all hold at rank `R = 1`. -/
theorem firstColErrRepair_repaired :
    let z₀' : Fin 2 → ℂ := ![1, 0]
    let X' := snapshotMatrixX (firstColErrOp (𝕜 := ℂ) *ᵥ ·) z₀' 2
    let Y' := snapshotMatrixY (firstColErrOp (𝕜 := ℂ) *ᵥ ·) z₀' 2
    z₀' ∈ LinearMap.range (firstColErrOp (𝕜 := ℂ)).mulVecLin ∧ (firstColErrOp (𝕜 := ℂ)).rank = 1 ∧
      ∃ φ₀ : Fin 1 → ℂ, z₀' = ∑ r : Fin 1, φ₀ r • (Pi.single 0 1 : Fin 2 → ℂ) ∧
        (∀ t : Fin 2, X'.col t = ∑ r : Fin 1, ((![2] : Fin 1 → ℂ) r ^ t.1 * φ₀ r) •
          (Pi.single 0 1 : Fin 2 → ℂ)) ∧
        Y' = ∑ r : Fin 1, Matrix.vecMulVec (φ₀ r • (Pi.single 0 1 : Fin 2 → ℂ))
          ((dmdTimeMatrix ![2] 2).col r) := by
  intro z₀' X' Y'
  have hx₀ : z₀' ∈ LinearMap.range (firstColErrOp (𝕜 := ℂ)).mulVecLin := ⟨![(2 : ℂ)⁻¹, 0], by
    ext i; fin_cases i <;> simp [z₀', firstColErrOp_def, Matrix.mulVec_diagonal]⟩
  have hY : Y' = firstColErrOp * X' := snapshotMatrixY_eq_mul_snapshotMatrixX _ _ 2
  obtain ⟨hrank, φ₀, hx₀_eq, hXt, _, hYt⟩ := first_col_repaired_of_mem_range (n := 2) (R := 1)
    (k := 1) rfl linearIndependent_single_split firstColErr_hv (fun _ ↦ by norm_num) firstColErr_hw
    hx₀ (snapshotMatrixX_col_eq_pow_mulVec_of_mul_eq hY.symm) hY
  exact ⟨hx₀, hrank, φ₀, hx₀_eq, hXt, hYt⟩
/-- Instantiates the unconditional kernel-decoupled repair directly on the `2 × 2` counterexample
`(firstColErrX, firstColErrY)`: `x₀` uses both eigenvectors `Pi.single 0 1` and `Pi.single 1 1`,
while `firstColErrX.col 1` and `firstColErrY` require only the single rank-`1` nonzero mode. -/
theorem firstColErr_kernel_decoupled :
    (firstColErrOp (𝕜 := ℂ)).rank = 1 ∧ ∃ (φ₀ : Fin 1 → ℂ) (ψ₀ : Fin 1 → ℂ),
      (firstColErrX (𝕜 := ℂ)).col 0 = (∑ r : Fin 1, φ₀ r • (Pi.single 0 1 : Fin 2 → ℂ)) +
        ∑ j : Fin 1, ψ₀ j • (Pi.single 1 1 : Fin 2 → ℂ) ∧
      (∀ t : Fin 2, 0 < t.1 → (firstColErrX (𝕜 := ℂ)).col t =
        ∑ r : Fin 1, ((![2] : Fin 1 → ℂ) r ^ t.1 * φ₀ r) • (Pi.single 0 1 : Fin 2 → ℂ)) ∧
      (firstColErrY (𝕜 := ℂ)) = ∑ r : Fin 1, Matrix.vecMulVec
        (φ₀ r • (Pi.single 0 1 : Fin 2 → ℂ)) ((dmdTimeMatrix ![2] 2).col r) := by
  have hY : (firstColErrY (𝕜 := ℂ)) = firstColErrOp * (firstColErrX (𝕜 := ℂ)) :=
    snapshotMatrixY_eq_mul_snapshotMatrixX _ _ 2
  obtain ⟨hrank, φ₀, ψ₀, hx₀, hXt, _, hYt⟩ := dmd_single_kernel_decoupled_repair (n := 2) (R := 1)
    (k := 1) rfl linearIndependent_single_split firstColErr_hv (fun _ ↦ by norm_num) firstColErr_hw
    firstColErrInit (snapshotMatrixX_col_eq_pow_mulVec_of_mul_eq hY.symm) hY
  exact ⟨hrank, φ₀, ψ₀, (by ext i; simp [firstColErrX_def] :
    (firstColErrX (𝕜 := ℂ)).col 0 = firstColErrInit).symm ▸ hx₀, hXt, hYt⟩
end Erratum2Repairs

/-! ### 3. Erratum 3: Section V unscaled growth exponent (`CHAOS_revision_1.tex:267`) -/

section Erratum3SyntheticTime
/-- Literal time-vector entry `exp (2π i (t + 1) α / 10 + β / 10)` printed at
`CHAOS_revision_1.tex:267`, omitting the time factor `t + 1` on `β / 10`. -/
noncomputable def syntheticLiteralTimeEntry (α β : ℝ) (t : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (((t + 1 : ℕ) : ℝ) * α / 10) + (β / 10))
/-- Definitional expansion of `Matrix.syntheticLiteralTimeEntry`. -/
theorem syntheticLiteralTimeEntry_def (α β : ℝ) (t : ℕ) :
    syntheticLiteralTimeEntry α β t =
      Complex.exp (2 * Real.pi * Complex.I * (((t + 1 : ℕ) : ℝ) * α / 10) + (β / 10)) := rfl
/-- The literal line-267 formula has constant modulus `Real.exp (β / 10)` across time (including
at `sectionVBeta 0 = 0.322` and `sectionVBeta 1 = -0.7883`) and fails the shift identity
`syntheticEigval α β * s t = s (t + 1)` whenever `β ≠ 0`. -/
theorem syntheticLiteralTime_const_norm_and_shift_ne (α β : ℝ) (hβ : β ≠ 0) (t : ℕ) :
    ‖syntheticLiteralTimeEntry α β t‖ = Real.exp (β / 10) ∧
      syntheticEigval α β * syntheticLiteralTimeEntry α β t ≠
        syntheticLiteralTimeEntry α β (t + 1) := by
  have norm_eq : ∀ s : ℕ, ‖syntheticLiteralTimeEntry α β s‖ = Real.exp (β / 10) := fun s ↦ by
    rw [syntheticLiteralTimeEntry_def, Complex.norm_exp]
    have hre : (2 * (Real.pi : ℂ) * Complex.I * ((((s + 1 : ℕ) : ℝ) : ℂ) * (α : ℂ) / 10) +
        (β : ℂ) / 10).re = β / 10 := by
      rw [show (2 : ℂ) * Real.pi * Complex.I * ((((s + 1 : ℕ) : ℝ) : ℂ) * (α : ℂ) / 10) +
          (β : ℂ) / 10 = ((2 * Real.pi * (((s + 1 : ℕ) : ℝ) * α / 10) : ℝ) : ℂ) * Complex.I +
            ((β / 10 : ℝ) : ℂ) from by push_cast; ring, Complex.add_re]
      simp
    rw [hre]
  refine ⟨norm_eq t, fun heq ↦ ?_⟩
  have hn := congrArg norm heq
  rw [norm_mul, norm_syntheticEigval, norm_eq t, norm_eq (t + 1), ← Real.exp_add] at hn
  exact hβ (by linarith [Real.exp_injective hn])
/-- **Repaired Section V geometric time evolution**: `syntheticTimeMatrix` satisfies the shift
identity `syntheticShiftTimeMatrix = lam * syntheticTimeMatrix` and strict growth (`0 < β`) or
decay (`β < 0`), instantiated on Section V parameters `sectionVLam`. -/
theorem syntheticTimeMatrix_shift_and_monotone {R : ℕ} (lam : Fin R → ℂ) (N : ℕ) :
    (∀ r (t : Fin N), syntheticShiftTimeMatrix lam N t r =
      lam r * syntheticTimeMatrix lam N t r) ∧
    (∀ t : ℕ, ‖sectionVLam 0 ^ (t + 1)‖ < ‖sectionVLam 0 ^ (t + 2)‖ ∧
      ‖sectionVLam 1 ^ (t + 2)‖ < ‖sectionVLam 1 ^ (t + 1)‖) := by
  obtain ⟨hdec, hgrow⟩ := sectionV_joint_witness.2.1
  have hpos0 : 0 < ‖sectionVLam 0‖ := zero_lt_one.trans hgrow
  have hpos1 : 0 < ‖sectionVLam 1‖ := norm_pos_iff.mpr fun h0 ↦ by
    have hSk : (syntheticTimeMatrix sectionVLam 100).kRank = 2 :=
      sectionV_joint_witness.2.2.2.2.2.2.2.2.1
    have h1 : 1 ≤ (syntheticTimeMatrix sectionVLam 100).kRank := by omega
    refine (one_le_kRank_iff.mp h1) 1 (funext fun t ↦ ?_)
    rw [col_apply, syntheticTimeMatrix_apply, h0, zero_pow (Nat.succ_ne_zero t.1), Pi.zero_apply]
  refine ⟨fun r t ↦ by rw [syntheticShiftTimeMatrix_apply, syntheticTimeMatrix_apply, pow_succ'],
    fun t ↦ ⟨?_, ?_⟩⟩
  · rw [norm_pow, norm_pow, pow_succ ‖sectionVLam 0‖ (t + 1)]
    exact lt_mul_of_one_lt_right (pow_pos hpos0 _) hgrow
  · rw [norm_pow, norm_pow, pow_succ ‖sectionVLam 1‖ (t + 1)]
    exact mul_lt_of_lt_one_right (pow_pos hpos1 _) hdec
end Erratum3SyntheticTime
end Papers.arxiv_2101_00555
