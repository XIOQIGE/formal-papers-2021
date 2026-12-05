module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Pfeiffer, Ludovic Righetti,
   "$\mathcal{N}$IPM-MPC: An Efficient Null-Space Method Based Interior-Point Method for Model
   Predictive Control", arXiv:2109.03338, https://arxiv.org/abs/2109.03338. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Papers.arxiv_2109_03338.MPCFormulation

/-!
# Sparse QR Decomposition of the MPC Equality Constraint Matrix

Formalizes Section 6 (``) of Kai Pfeiffer and Ludovic Righetti
(`arXiv:2109.03338`) on the permuting sparse QR decomposition of the equality-constraint matrix
$A_e$, including sign and subscript repairs for Cases 1 and 2:

1. **Condition ratio & threshold**: `qrCondThreshold` ($\xi = 10$) and the guarded ratio
   `approxCondRatio` (`one_le_approxCondRatio`, `approxCondRatio_one`).
2. **Column permutations & block structure**: `sparseQRPerm1Equiv`, `sparseQRPerm2Equiv`,
   `sparseQRPerm3Equiv`, left/right projections `eqMatLeftBlock` / `eqMatRightBlock`, and Case 3
   unconditional unit determinant (`det_eqMatLeftBlock_perm3`, `isUnit_eqMatLeftBlock_perm3`).
3. **Repaired Cases 1–3 & unified selector**: `sparseQRCase1Q` / `sparseQRCase1R`,
   `sparseQRCase2Q` / `sparseQRCase2R`, `exists_sparseQRCase3` via Householder QR, and
   `selectSparseQRPerm` / `exists_sparseQR_selected`.

The downstream equality-feasibility solve, dual-multiplier step reuse, and concrete Case 1–3
counterexamples and witnesses live in `Papers.arxiv_2109_03338.SparseQRSolve`.

## Main declarations

In namespace `Papers.arxiv_2109_03338`:
- Condition ratio: `qrCondThreshold`, `approxCondRatio`, `approxCondRatio_nonneg`,
  `approxCondRatio_eq_div`, `one_le_approxCondRatio`, `approxCondRatio_one`.
- Block structure & permutations: `blockDiagMat`, `blockSuperDiagMat`, `blockSubDiagMat`,
  `blockDiagMat_mem_unitaryGroup`, `blockDiagMat_mul_blockSuperDiagMat`,
  `blockDiagMat_mul_blockDiagMat`, `isUnit_blockSuperDiagMat_of_posDiag`,
  `sparseQRPerm1Equiv`, `sparseQRPerm2Equiv`, `sparseQRPerm3Equiv`,
  `eqMatLeftBlock`, `eqMatRightBlock`, `fromCols_eqMatLeftBlock_eqMatRightBlock`,
  `eqMatLeftBlock_perm1`, `eqMatRightBlock_perm1`, `eqMatLeftBlock_perm2`,
  `eqMatRightBlock_perm2_succ`, `eqMatLeftBlock_perm3`, `eqMatRightBlock_perm3`,
  `det_eqMatLeftBlock_perm3`, `isUnit_eqMatLeftBlock_perm3`.
- Repaired QR & selector: `sparseQRCase1Q`, `sparseQRCase1R`, `sparseQRCase1Q_mem_unitaryGroup`,
  `sparseQRCase1R_isUpperTriangular`, `sparseQRCase1R_diag_pos`, `sparseQRCase1R_isUnit`,
  `eqMatLeftBlock_perm1_eq_sparseQRCase1`, `sparseQRCase2Q`, `sparseQRCase2R`,
  `sparseQRCase2Q_mem_unitaryGroup`, `sparseQRCase2R_isUpperTriangular`, `sparseQRCase2R_diag_pos`,
  `sparseQRCase2R_isUnit`, `eqMatLeftBlock_perm2_eq_sparseQRCase2`, `exists_sparseQRCase3`,
  `selectSparseQRPerm`, `selectSparseQRPerm_case1`, `selectSparseQRPerm_case2`,
  `selectSparseQRPerm_case3`, `exists_sparseQR_selected`.

## Source correspondence

Corresponds to `mpcIntPt.tex` (`arXiv:2109.03338`), Section 6
(``, lines 506–566):
- Line 509 ($\xi = 10$, $\tilde{\kappa}$): `qrCondThreshold`, `approxCondRatio`,
  `one_le_approxCondRatio`, `approxCondRatio_one`.
- Lines 511–521 (Case 1, $P_1$): `sparseQRPerm1Equiv`, `eqMatLeftBlock_perm1`,
  `eqMatRightBlock_perm1`, `sparseQRCase1Q`, `sparseQRCase1R`,
  `eqMatLeftBlock_perm1_eq_sparseQRCase1`.
- Lines 522–552 (Case 2, $P_2$): `sparseQRPerm2Equiv`, `eqMatLeftBlock_perm2`,
  `eqMatRightBlock_perm2_succ`, `sparseQRCase2Q`, `sparseQRCase2R`,
  `eqMatLeftBlock_perm2_eq_sparseQRCase2`.
- Lines 553–566 (Case 3, $P_3$): `sparseQRPerm3Equiv`, `eqMatLeftBlock_perm3`,
  `eqMatRightBlock_perm3`, `det_eqMatLeftBlock_perm3`, `isUnit_eqMatLeftBlock_perm3`,
  `exists_sparseQRCase3`.
- Lines 509–566 (selector): `selectSparseQRPerm`, `exists_sparseQR_selected`.

## Formalization Notes

In `mpcIntPt.tex` (`arXiv:2109.03338`), Section 6:
1. **Case 1 sign mismatch (lines 513–520)**: Printed $Q = \mathrm{diag}(Q_{\hat{u},e})$ and
   $R = \mathrm{diag}(R_{\hat{u},e})$ multiply to $\mathrm{diag}(+B_{\hat{u},e})$ rather than
   $\mathrm{diag}(-B_{\hat{u},e})$; repaired by `sparseQRCase1Q` (`-Q_{\hat{u},e}`).
2. **Case 2 sign and subscript mismatch (lines 524–551)**: Printed
   $Q = \mathrm{diag}(Q_{\hat{u},e}, Q_{x,e}, \dots)$ and $R$ with positive superdiagonal
   $(Q_{u,e}^\top, Q_{x,e}^\top, \dots)$ (also printing $Q_{u,e}^\top$ instead of
   $Q_{\hat{u},e}^\top$ at line 545) multiply to $+B_{\hat{u},e}$ and $+A_{x,e}$ on the diagonal;
   repaired by `sparseQRCase2Q` and `sparseQRCase2R`. (Counterexamples formalized in
   `SparseQRSolve.lean`.)
-/

public section

open scoped Matrix

namespace Papers.arxiv_2109_03338

/-! ### 1. Approximate Condition Ratio and Threshold -/

section ConditionRatio

/-- Threshold `ξ = 10` for selecting among the three sparse QR column orderings. -/
def qrCondThreshold : ℝ := 10

/-- Definitional unfolding of `qrCondThreshold`. -/
theorem qrCondThreshold_def : qrCondThreshold = 10 := by rfl

/-- Guarded approximate condition ratio `max_i |R i i| / min_i |R i i|` of a square matrix
`R : Matrix (Fin n) (Fin n) ℝ`, explicitly guarded to `0` when `n = 0` or `min_i |R i i| = 0`. -/
noncomputable def approxCondRatio {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  if hn : 0 < n then
    let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    let maxDiag := Finset.univ.sup' hne fun i : Fin n ↦ |R i i|
    let minDiag := Finset.univ.inf' hne fun i : Fin n ↦ |R i i|
    if minDiag = 0 then 0 else maxDiag / minDiag
  else 0

/-- Definitional unfolding of `approxCondRatio`. -/
theorem approxCondRatio_def {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) :
    approxCondRatio R =
      if hn : 0 < n then
        let hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
        let maxDiag := Finset.univ.sup' hne fun i : Fin n ↦ |R i i|
        let minDiag := Finset.univ.inf' hne fun i : Fin n ↦ |R i i|
        if minDiag = 0 then 0 else maxDiag / minDiag
      else 0 := by rfl

@[simp, grind =]
theorem approxCondRatio_zero_dim (R : Matrix (Fin 0) (Fin 0) ℝ) : approxCondRatio R = 0 := by
  simp [approxCondRatio_def]

/-- `approxCondRatio R` is always nonnegative. -/
theorem approxCondRatio_nonneg {n : ℕ} (R : Matrix (Fin n) (Fin n) ℝ) : 0 ≤ approxCondRatio R := by
  rw [approxCondRatio_def]
  by_cases hn : 0 < n
  · simp only [hn, ↓reduceDIte]
    by_cases hmin :
        (Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i : Fin n ↦ |R i i|) = 0
    · simp [hmin]
    · simp only [hmin, ↓reduceIte]
      refine div_nonneg ?_ (Finset.le_inf' _ _ fun i _ ↦ abs_nonneg _)
      exact le_trans (abs_nonneg _)
        (Finset.le_sup' (fun i : Fin n ↦ |R i i|) (Finset.mem_univ ⟨0, hn⟩))
  · simp [hn]

/-- Explicit ratio formula for `approxCondRatio R` when `0 < n` and every diagonal entry of `R`
is nonzero. -/
theorem approxCondRatio_eq_div {n : ℕ} (hn : 0 < n) {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : ∀ i, 0 < |R i i|) :
    approxCondRatio R =
      (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i : Fin n ↦ |R i i|) /
        (Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i : Fin n ↦ |R i i|) := by
  have hmin_pos :
      0 < Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i : Fin n ↦ |R i i| :=
    (Finset.lt_inf'_iff _).mpr fun i _ ↦ hR i
  simp [approxCondRatio_def, hn, hmin_pos.ne']

/-- For `0 < n` and a matrix `R` with nonzero diagonal everywhere, `1 ≤ approxCondRatio R`. -/
theorem one_le_approxCondRatio {n : ℕ} (hn : 0 < n) {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : ∀ i, 0 < |R i i|) : 1 ≤ approxCondRatio R := by
  rw [approxCondRatio_eq_div hn hR]
  have hmin_pos :
      0 < Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i : Fin n ↦ |R i i| :=
    (Finset.lt_inf'_iff _).mpr fun i _ ↦ hR i
  have hle :
      (Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i : Fin n ↦ |R i i|) ≤
        Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun i : Fin n ↦ |R i i| :=
    le_trans (Finset.inf'_le _ (Finset.mem_univ ⟨0, hn⟩))
      (Finset.le_sup' (fun i : Fin n ↦ |R i i|) (Finset.mem_univ ⟨0, hn⟩))
  exact (one_le_div hmin_pos).mpr hle

/-- On positive dimensions `0 < n`, the approximate condition ratio of the identity matrix
equals `1`. -/
theorem approxCondRatio_one {n : ℕ} (hn : 0 < n) :
    approxCondRatio (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  have hR : ∀ i : Fin n, 0 < |(1 : Matrix (Fin n) (Fin n) ℝ) i i| := fun i ↦ by simp
  rw [approxCondRatio_eq_div hn hR]
  have hf : ∀ i : Fin n, |(1 : Matrix (Fin n) (Fin n) ℝ) i i| = 1 := fun i ↦ by simp
  have hsup : (Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      fun i : Fin n ↦ |(1 : Matrix (Fin n) (Fin n) ℝ) i i|) = 1 :=
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ (hf i).le)
      (hf ⟨0, hn⟩ ▸ Finset.le_sup' (fun i : Fin n ↦ |(1 : Matrix (Fin n) (Fin n) ℝ) i i|)
        (Finset.mem_univ ⟨0, hn⟩))
  have hinf : (Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      fun i : Fin n ↦ |(1 : Matrix (Fin n) (Fin n) ℝ) i i|) = 1 :=
    le_antisymm
      (hf ⟨0, hn⟩ ▸ Finset.inf'_le (fun i : Fin n ↦ |(1 : Matrix (Fin n) (Fin n) ℝ) i i|)
        (Finset.mem_univ ⟨0, hn⟩))
      (Finset.le_inf' _ _ fun i _ ↦ (hf i).ge)
  rw [hsup, hinf, div_one]

end ConditionRatio

/-! ### 2. Block-Structured Matrices and Column Permutations -/

section BlockStructure

private lemma mem_unitaryGroup_reindex_finProdFinEquiv_iff {T nx : ℕ}
    {Q : Matrix (Fin T × Fin nx) (Fin T × Fin nx) ℝ} :
    Q.reindex finProdFinEquiv finProdFinEquiv ∈ Matrix.unitaryGroup (Fin (T * nx)) ℝ ↔
      Q ∈ Matrix.unitaryGroup (Fin T × Fin nx) ℝ := by
  let e := Matrix.reindexAlgEquiv ℝ ℝ (finProdFinEquiv : Fin T × Fin nx ≃ Fin (T * nx))
  have hstar : star (Q.reindex finProdFinEquiv finProdFinEquiv) =
      (star Q).reindex finProdFinEquiv finProdFinEquiv := by
    ext i j; simp [Matrix.star_apply, Matrix.reindex_apply]
  constructor <;> intro hQ <;> rw [Matrix.mem_unitaryGroup_iff] at hQ ⊢
  · apply e.injective; rw [map_mul, map_one]
    change Q.reindex finProdFinEquiv finProdFinEquiv *
      (star Q).reindex finProdFinEquiv finProdFinEquiv = 1
    rwa [← hstar]
  · rw [hstar]; change e Q * e (star Q) = 1; rw [← map_mul, hQ, map_one]

private lemma neg_mem_unitaryGroup {α : Type*} [Fintype α] [DecidableEq α]
    {Q : Matrix α α ℝ} (hQ : Q ∈ Matrix.unitaryGroup α ℝ) : (-Q) ∈ Matrix.unitaryGroup α ℝ := by
  rw [Matrix.mem_unitaryGroup_iff] at hQ ⊢
  simpa [star_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg] using hQ

private lemma unitaryGroup_mul_transpose_self {α : Type*} [Fintype α] [DecidableEq α]
    {Q : Matrix α α ℝ} (hQ : Q ∈ Matrix.unitaryGroup α ℝ) : Q * Qᵀ = 1 := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.mem_unitaryGroup_iff.mp hQ

/-- Block-diagonal matrix on `Fin T × Fin nx` with `k`-th diagonal block `D k`. -/
def blockDiagMat {T nx : ℕ} (D : Fin T → Matrix (Fin nx) (Fin nx) ℝ) :
    Matrix (Fin T × Fin nx) (Fin T × Fin nx) ℝ :=
  Matrix.of fun ⟨k, a⟩ ⟨j, b⟩ ↦ if k = j then D k a b else 0

/-- Definitional unfolding of `blockDiagMat`. -/
theorem blockDiagMat_def {T nx : ℕ} (D : Fin T → Matrix (Fin nx) (Fin nx) ℝ) :
    blockDiagMat D = Matrix.of fun ⟨k, a⟩ ⟨j, b⟩ ↦ if k = j then D k a b else 0 := by rfl

@[simp, grind =] theorem blockDiagMat_apply {T nx : ℕ}
    (D : Fin T → Matrix (Fin nx) (Fin nx) ℝ) (k j : Fin T) (a b : Fin nx) :
    blockDiagMat D (k, a) (j, b) = if k = j then D k a b else 0 := by rfl

/-- Block-diagonal matrix of orthogonal blocks is orthogonal. -/
theorem blockDiagMat_mem_unitaryGroup {T nx : ℕ} {D : Fin T → Matrix (Fin nx) (Fin nx) ℝ}
    (hD : ∀ k, D k ∈ Matrix.unitaryGroup (Fin nx) ℝ) :
    blockDiagMat D ∈ Matrix.unitaryGroup (Fin T × Fin nx) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨k, a⟩ ⟨j, b⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hterm : ∀ l : Fin T,
      (∑ c : Fin nx, blockDiagMat D (k, a) (l, c) * (star (blockDiagMat D)) (l, c) (j, b)) =
        if k = l then if j = l then (D k * star (D j)) a b else 0 else 0 := fun l ↦ by
    by_cases hkl : k = l
    · subst hkl; by_cases hjl : j = k <;> simp [hjl, Matrix.mul_apply, Matrix.star_apply]
    · simp [hkl]
  simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  by_cases hkj : k = j
  · subst hkj; simp [Matrix.one_apply, Matrix.mem_unitaryGroup_iff.mp (hD k)]
  · simp [hkj, Ne.symm hkj]

/-- Block-superdiagonal matrix on `Fin T × Fin nx` whose `k`-th diagonal block is `D k` and
`(k, k + 1)` superdiagonal block is `U k`. -/
def blockSuperDiagMat {T nx : ℕ} (D U : Fin T → Matrix (Fin nx) (Fin nx) ℝ) :
    Matrix (Fin T × Fin nx) (Fin T × Fin nx) ℝ :=
  Matrix.of fun ⟨k, a⟩ ⟨j, b⟩ ↦
    if k = j then D k a b else if k.1 + 1 = j.1 then U k a b else 0

/-- Definitional unfolding of `blockSuperDiagMat`. -/
theorem blockSuperDiagMat_def {T nx : ℕ} (D U : Fin T → Matrix (Fin nx) (Fin nx) ℝ) :
    blockSuperDiagMat D U =
      Matrix.of fun ⟨k, a⟩ ⟨j, b⟩ ↦
        if k = j then D k a b else if k.1 + 1 = j.1 then U k a b else 0 := by rfl

@[simp, grind =] theorem blockSuperDiagMat_apply {T nx : ℕ}
    (D U : Fin T → Matrix (Fin nx) (Fin nx) ℝ) (k j : Fin T) (a b : Fin nx) :
    blockSuperDiagMat D U (k, a) (j, b) =
      if k = j then D k a b else if k.1 + 1 = j.1 then U k a b else 0 := by rfl

/-- Left multiplication of `blockSuperDiagMat` by `blockDiagMat` acts blockwise. -/
theorem blockDiagMat_mul_blockSuperDiagMat {T nx : ℕ}
    (D₁ D₂ U₂ : Fin T → Matrix (Fin nx) (Fin nx) ℝ) :
    blockDiagMat D₁ * blockSuperDiagMat D₂ U₂ =
      blockSuperDiagMat (fun k ↦ D₁ k * D₂ k) (fun k ↦ D₁ k * U₂ k) := by
  ext ⟨k, a⟩ ⟨j, b⟩; rw [Matrix.mul_apply, Fintype.sum_prod_type]
  have hterm : ∀ l : Fin T,
      (∑ c : Fin nx, blockDiagMat D₁ (k, a) (l, c) * blockSuperDiagMat D₂ U₂ (l, c) (j, b)) =
        if k = l then
          if k = j then (D₁ k * D₂ k) a b
          else if k.1 + 1 = j.1 then (D₁ k * U₂ k) a b else 0
        else 0 := fun l ↦ by
    by_cases hkl : k = l
    · subst hkl; by_cases hkj : k = j
      · subst hkj; simp [Matrix.mul_apply]
      · by_cases hsucc : k.1 + 1 = j.1 <;> simp [hkj, hsucc, Matrix.mul_apply]
    · simp [hkl]
  simp_rw [hterm]; simp [blockSuperDiagMat_apply]

/-- Multiplication of two `blockDiagMat` matrices acts blockwise. -/
theorem blockDiagMat_mul_blockDiagMat {T nx : ℕ} (D₁ D₂ : Fin T → Matrix (Fin nx) (Fin nx) ℝ) :
    blockDiagMat D₁ * blockDiagMat D₂ = blockDiagMat fun k ↦ D₁ k * D₂ k := by
  have h1 : blockDiagMat D₂ = blockSuperDiagMat D₂ 0 := by
    ext ⟨k, a⟩ ⟨j, b⟩; by_cases h : k = j <;> simp [h]
  have h2 : blockDiagMat (fun k ↦ D₁ k * D₂ k) =
      blockSuperDiagMat (fun k ↦ D₁ k * D₂ k) (fun k ↦ D₁ k * (0 : Fin T → _) k) := by
    ext ⟨k, a⟩ ⟨j, b⟩; by_cases h : k = j <;> simp [h]
  rw [h1, h2, blockDiagMat_mul_blockSuperDiagMat]

private lemma finProdFinEquiv_lt_iff {T nx : ℕ} {ki kj : Fin T} {ai aj : Fin nx} :
    finProdFinEquiv (ki, ai) < finProdFinEquiv (kj, aj) ↔
      ki.1 < kj.1 ∨ (ki = kj ∧ ai < aj) := by
  simp only [Fin.lt_def, Fin.ext_iff, finProdFinEquiv]
  change ai.1 + nx * ki.1 < aj.1 + nx * kj.1 ↔ ki.1 < kj.1 ∨ ki.1 = kj.1 ∧ ai.1 < aj.1
  have hai := ai.isLt; have haj := aj.isLt
  constructor <;> intro h
  · rcases Nat.lt_trichotomy ki.1 kj.1 with hlt | heq | hgt
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, by rw [heq] at h; omega⟩
    · have : nx * (kj.1 + 1) ≤ nx * ki.1 := Nat.mul_le_mul_left nx hgt
      rw [mul_add, mul_one] at this; omega
  · rcases h with hlt | ⟨heq, hlt⟩
    · have : nx * (ki.1 + 1) ≤ nx * kj.1 := Nat.mul_le_mul_left nx hlt
      rw [mul_add, mul_one] at this; omega
    · rw [heq]; omega

private lemma isUpperTriangular_reindex_blockSuperDiagMat_aux {T nx : ℕ}
    {D U : Fin T → Matrix (Fin nx) (Fin nx) ℝ} (hD : ∀ k, (D k).IsUpperTriangular) :
    ((blockSuperDiagMat D U).reindex finProdFinEquiv finProdFinEquiv).IsUpperTriangular := by
  intro i j hji
  obtain ⟨⟨ki, ai⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨kj, aj⟩, rfl⟩ := finProdFinEquiv.surjective j
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Equiv.symm_apply_apply, blockSuperDiagMat_apply]
  rcases finProdFinEquiv_lt_iff.mp hji with hlt | ⟨heq, hlt⟩
  · have hne : ki ≠ kj := fun h ↦ hlt.ne (congrArg Fin.val h.symm)
    have hnsucc : ki.1 + 1 ≠ kj.1 := by omega
    simp [hne, hnsucc]
  · subst heq; simp [hD kj hlt]

private lemma isUnit_reindex_iff {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    [DecidableEq β] (e : α ≃ β) (M : Matrix α α ℝ) : IsUnit (M.reindex e e) ↔ IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det, Matrix.det_reindex_self]

/-- Any block-superdiagonal matrix `blockSuperDiagMat D U` with upper-triangular diagonal blocks
having strictly positive diagonal entries is invertible. -/
theorem isUnit_blockSuperDiagMat_of_posDiag {T nx : ℕ}
    {D U : Fin T → Matrix (Fin nx) (Fin nx) ℝ}
    (hD : ∀ k, (D k).IsUpperTriangular) (hpos : ∀ k a, 0 < D k a a) :
    IsUnit (blockSuperDiagMat D U) := by
  rw [← isUnit_reindex_iff finProdFinEquiv, Matrix.isUnit_iff_isUnit_det]
  have htri := isUpperTriangular_reindex_blockSuperDiagMat_aux (U := U) hD
  rw [Matrix.det_of_isUpperTriangular htri, isUnit_iff_ne_zero]
  refine Finset.prod_ne_zero_iff.mpr fun idx _ ↦ ?_
  obtain ⟨⟨k, a⟩, rfl⟩ := finProdFinEquiv.surjective idx
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, blockSuperDiagMat_apply]
  simp only [↓reduceIte]; exact (hpos k a).ne'

/-- Block-subdiagonal matrix on `Fin T × Fin nx` whose `k`-th diagonal block is `D k` and
`(j + 1, j)` subdiagonal block is `L k`. -/
def blockSubDiagMat {T nx : ℕ} (D L : Fin T → Matrix (Fin nx) (Fin nx) ℝ) :
    Matrix (Fin T × Fin nx) (Fin T × Fin nx) ℝ :=
  Matrix.of fun ⟨k, a⟩ ⟨j, b⟩ ↦
    if k = j then D k a b else if j.1 + 1 = k.1 then L k a b else 0

/-- Definitional unfolding of `blockSubDiagMat`. -/
theorem blockSubDiagMat_def {T nx : ℕ} (D L : Fin T → Matrix (Fin nx) (Fin nx) ℝ) :
    blockSubDiagMat D L =
      Matrix.of fun ⟨k, a⟩ ⟨j, b⟩ ↦
        if k = j then D k a b else if j.1 + 1 = k.1 then L k a b else 0 := by rfl

@[simp, grind =] theorem blockSubDiagMat_apply {T nx : ℕ}
    (D L : Fin T → Matrix (Fin nx) (Fin nx) ℝ) (k j : Fin T) (a b : Fin nx) :
    blockSubDiagMat D L (k, a) (j, b) =
      if k = j then D k a b else if j.1 + 1 = k.1 then L k a b else 0 := by rfl

/-- First column-permutation equivalence `P₁`: left half selects controls `u(0)..u(T - 1)` and
right half selects states `x(1)..x(T)`. -/
def sparseQRPerm1Equiv (T nx : ℕ) :
    (Fin T × Fin nx) ⊕ (Fin T × Fin nx) ≃ MPCVarIdx T nx nx where
  toFun := Sum.elim (fun ⟨k, a⟩ ↦ (k, Sum.inl a)) (fun ⟨k, a⟩ ↦ (k, Sum.inr a))
  invFun := fun ⟨k, s⟩ ↦ Sum.elim (fun a ↦ Sum.inl (k, a)) (fun a ↦ Sum.inr (k, a)) s
  left_inv := by rintro (⟨k, a⟩ | ⟨k, a⟩) <;> rfl
  right_inv := by rintro ⟨k, a | a⟩ <;> rfl

@[simp, grind =] theorem sparseQRPerm1Equiv_apply_inl (T nx : ℕ) (k : Fin T) (a : Fin nx) :
    sparseQRPerm1Equiv T nx (Sum.inl (k, a)) = (k, Sum.inl a) := by rfl
@[simp, grind =] theorem sparseQRPerm1Equiv_apply_inr (T nx : ℕ) (k : Fin T) (a : Fin nx) :
    sparseQRPerm1Equiv T nx (Sum.inr (k, a)) = (k, Sum.inr a) := by rfl
@[simp, grind =] theorem sparseQRPerm1Equiv_symm_inl (T nx : ℕ) (k : Fin T) (a : Fin nx) :
    (sparseQRPerm1Equiv T nx).symm (k, Sum.inl a) = Sum.inl (k, a) := by rfl
@[simp, grind =] theorem sparseQRPerm1Equiv_symm_inr (T nx : ℕ) (k : Fin T) (a : Fin nx) :
    (sparseQRPerm1Equiv T nx).symm (k, Sum.inr a) = Sum.inr (k, a) := by rfl

/-- Second column-permutation equivalence `P₂`: for `T = m + 1`, left half selects
`[u(0), x(1), ..., x(m)]` and right half selects `[u(1), ..., u(m), x(T)]`. -/
def sparseQRPerm2Equiv :
    (T nx : ℕ) → (Fin T × Fin nx) ⊕ (Fin T × Fin nx) ≃ MPCVarIdx T nx nx
  | 0, _ => Equiv.equivOfIsEmpty _ _
  | m + 1, _ =>
      { toFun := Sum.elim
          (fun ⟨k, b⟩ ↦ Fin.cases (0, Sum.inl b) (fun l ↦ (l.castSucc, Sum.inr b)) k)
          (fun ⟨k, b⟩ ↦ Fin.lastCases (Fin.last m, Sum.inr b) (fun l ↦ (l.succ, Sum.inl b)) k)
        invFun := fun ⟨k, s⟩ ↦ match s with
          | Sum.inl b => Fin.cases (Sum.inl (0, b)) (fun l ↦ Sum.inr (l.castSucc, b)) k
          | Sum.inr b => Fin.lastCases (Sum.inr (Fin.last m, b)) (fun l ↦ Sum.inl (l.succ, b)) k
        left_inv := by
          rintro (⟨k, b⟩ | ⟨k, b⟩)
          · induction k using Fin.cases <;> simp
          · induction k using Fin.lastCases <;> simp
        right_inv := by
          rintro ⟨k, b | b⟩
          · induction k using Fin.cases <;> simp
          · induction k using Fin.lastCases <;> simp }

@[simp, grind =] theorem sparseQRPerm2Equiv_apply_inl_zero (m nx : ℕ) (b : Fin nx) :
    sparseQRPerm2Equiv (m + 1) nx (Sum.inl (0, b)) = (0, Sum.inl b) := by rfl
@[simp, grind =] theorem sparseQRPerm2Equiv_apply_inl_succ (m nx : ℕ) (l : Fin m) (b : Fin nx) :
    sparseQRPerm2Equiv (m + 1) nx (Sum.inl (l.succ, b)) = (l.castSucc, Sum.inr b) := by rfl
@[simp, grind =] theorem sparseQRPerm2Equiv_apply_inr_castSucc (m nx : ℕ) (l : Fin m)
    (b : Fin nx) :
    sparseQRPerm2Equiv (m + 1) nx (Sum.inr (l.castSucc, b)) = (l.succ, Sum.inl b) := by
  simp [sparseQRPerm2Equiv]
@[simp, grind =] theorem sparseQRPerm2Equiv_apply_inr_last (m nx : ℕ) (b : Fin nx) :
    sparseQRPerm2Equiv (m + 1) nx (Sum.inr (Fin.last m, b)) = (Fin.last m, Sum.inr b) := by
  simp [sparseQRPerm2Equiv]
@[simp, grind =] theorem sparseQRPerm2Equiv_symm_inl_zero (m nx : ℕ) (b : Fin nx) :
    (sparseQRPerm2Equiv (m + 1) nx).symm (0, Sum.inl b) = Sum.inl (0, b) := by
  exact (sparseQRPerm2Equiv (m + 1) nx).symm_apply_eq.mpr
    (sparseQRPerm2Equiv_apply_inl_zero m nx b).symm
@[simp, grind =] theorem sparseQRPerm2Equiv_symm_inl_succ (m nx : ℕ) (l : Fin m) (b : Fin nx) :
    (sparseQRPerm2Equiv (m + 1) nx).symm (l.succ, Sum.inl b) = Sum.inr (l.castSucc, b) := by
  exact (sparseQRPerm2Equiv (m + 1) nx).symm_apply_eq.mpr
    (sparseQRPerm2Equiv_apply_inr_castSucc m nx l b).symm
@[simp, grind =] theorem sparseQRPerm2Equiv_symm_inr_castSucc (m nx : ℕ) (l : Fin m)
    (b : Fin nx) :
    (sparseQRPerm2Equiv (m + 1) nx).symm (l.castSucc, Sum.inr b) = Sum.inl (l.succ, b) := by
  exact (sparseQRPerm2Equiv (m + 1) nx).symm_apply_eq.mpr
    (sparseQRPerm2Equiv_apply_inl_succ m nx l b).symm
@[simp, grind =] theorem sparseQRPerm2Equiv_symm_inr_last (m nx : ℕ) (b : Fin nx) :
    (sparseQRPerm2Equiv (m + 1) nx).symm (Fin.last m, Sum.inr b) = Sum.inr (Fin.last m, b) := by
  exact (sparseQRPerm2Equiv (m + 1) nx).symm_apply_eq.mpr
    (sparseQRPerm2Equiv_apply_inr_last m nx b).symm

/-- Third column-permutation equivalence `P₃`: left half selects states `x(1)..x(T)` and right
half selects controls `u(0)..u(T - 1)`. -/
def sparseQRPerm3Equiv (T nx : ℕ) :
    (Fin T × Fin nx) ⊕ (Fin T × Fin nx) ≃ MPCVarIdx T nx nx where
  toFun := Sum.elim (fun ⟨k, a⟩ ↦ (k, Sum.inr a)) (fun ⟨k, a⟩ ↦ (k, Sum.inl a))
  invFun := fun ⟨k, s⟩ ↦ Sum.elim (fun a ↦ Sum.inr (k, a)) (fun a ↦ Sum.inl (k, a)) s
  left_inv := by rintro (⟨k, a⟩ | ⟨k, a⟩) <;> rfl
  right_inv := by rintro ⟨k, a | a⟩ <;> rfl

@[simp, grind =] theorem sparseQRPerm3Equiv_apply_inl (T nx : ℕ) (k : Fin T) (a : Fin nx) :
    sparseQRPerm3Equiv T nx (Sum.inl (k, a)) = (k, Sum.inr a) := by rfl
@[simp, grind =] theorem sparseQRPerm3Equiv_apply_inr (T nx : ℕ) (k : Fin T) (a : Fin nx) :
    sparseQRPerm3Equiv T nx (Sum.inr (k, a)) = (k, Sum.inl a) := by rfl
@[simp, grind =] theorem sparseQRPerm3Equiv_symm_inl (T nx : ℕ) (k : Fin T) (a : Fin nx) :
    (sparseQRPerm3Equiv T nx).symm (k, Sum.inl a) = Sum.inr (k, a) := by rfl
@[simp, grind =] theorem sparseQRPerm3Equiv_symm_inr (T nx : ℕ) (k : Fin T) (a : Fin nx) :
    (sparseQRPerm3Equiv T nx).symm (k, Sum.inr a) = Sum.inl (k, a) := by rfl

/-- Left square `T * nx × T * nx` block of `(mpcEqMat P).submatrix id e`. -/
noncomputable def eqMatLeftBlock {T nx nu mi : ℕ} (P : MPCProblem T nx nu mi)
    (e : (Fin T × Fin nx) ⊕ (Fin T × Fin nx) ≃ MPCVarIdx T nu nx) :
    Matrix (Fin T × Fin nx) (Fin T × Fin nx) ℝ :=
  ((mpcEqMat P).submatrix id e).submatrix id Sum.inl

/-- Definitional unfolding of `eqMatLeftBlock`. -/
theorem eqMatLeftBlock_def {T nx nu mi : ℕ} (P : MPCProblem T nx nu mi)
    (e : (Fin T × Fin nx) ⊕ (Fin T × Fin nx) ≃ MPCVarIdx T nu nx) :
    eqMatLeftBlock P e = ((mpcEqMat P).submatrix id e).submatrix id Sum.inl := by rfl

@[simp, grind =] theorem eqMatLeftBlock_apply {T nx nu mi : ℕ} (P : MPCProblem T nx nu mi)
    (e : (Fin T × Fin nx) ⊕ (Fin T × Fin nx) ≃ MPCVarIdx T nu nx) (r c : Fin T × Fin nx) :
    eqMatLeftBlock P e r c = mpcEqMat P r (e (Sum.inl c)) := by rfl

/-- Right square `T * nx × T * nx` block `D` of `(mpcEqMat P).submatrix id e`. -/
noncomputable def eqMatRightBlock {T nx nu mi : ℕ} (P : MPCProblem T nx nu mi)
    (e : (Fin T × Fin nx) ⊕ (Fin T × Fin nx) ≃ MPCVarIdx T nu nx) :
    Matrix (Fin T × Fin nx) (Fin T × Fin nx) ℝ :=
  ((mpcEqMat P).submatrix id e).submatrix id Sum.inr

/-- Definitional unfolding of `eqMatRightBlock`. -/
theorem eqMatRightBlock_def {T nx nu mi : ℕ} (P : MPCProblem T nx nu mi)
    (e : (Fin T × Fin nx) ⊕ (Fin T × Fin nx) ≃ MPCVarIdx T nu nx) :
    eqMatRightBlock P e = ((mpcEqMat P).submatrix id e).submatrix id Sum.inr := by rfl

@[simp, grind =] theorem eqMatRightBlock_apply {T nx nu mi : ℕ} (P : MPCProblem T nx nu mi)
    (e : (Fin T × Fin nx) ⊕ (Fin T × Fin nx) ≃ MPCVarIdx T nu nx) (r c : Fin T × Fin nx) :
    eqMatRightBlock P e r c = mpcEqMat P r (e (Sum.inr c)) := by rfl

/-- Horizontal concatenation of `eqMatLeftBlock` and `eqMatRightBlock` equals
`(mpcEqMat P).submatrix id e`. -/
theorem fromCols_eqMatLeftBlock_eqMatRightBlock {T nx nu mi : ℕ} (P : MPCProblem T nx nu mi)
    (e : (Fin T × Fin nx) ⊕ (Fin T × Fin nx) ≃ MPCVarIdx T nu nx) :
    Matrix.fromCols (eqMatLeftBlock P e) (eqMatRightBlock P e) = (mpcEqMat P).submatrix id e := by
  ext r (c | c) <;> rfl

/-- In Case 1 (`P₁`), the left block of `A_e P₁` is `diag(-B_{u,e}, ..., -B_{u,e})`. -/
theorem eqMatLeftBlock_perm1 {T nx mi : ℕ} (P : MPCProblem T nx nx mi) :
    eqMatLeftBlock P (sparseQRPerm1Equiv T nx) = blockDiagMat fun _ ↦ -P.bUe := by
  ext ⟨k, a⟩ ⟨j, b⟩
  rw [eqMatLeftBlock_apply, sparseQRPerm1Equiv_apply_inl, mpcEqMat_inl, blockDiagMat_apply]
  by_cases h : k = j <;> simp [h, eq_comm]

/-- In Case 1 (`P₁`), the right block `D` of `A_e P₁` has diagonal `I` and subdiagonal
`-A_{x,e}`. -/
theorem eqMatRightBlock_perm1 {T nx mi : ℕ} (P : MPCProblem T nx nx mi) :
    eqMatRightBlock P (sparseQRPerm1Equiv T nx) =
      blockSubDiagMat (fun _ ↦ 1) (fun _ ↦ -P.aXe) := by
  ext ⟨k, a⟩ ⟨j, b⟩
  rw [eqMatRightBlock_apply, sparseQRPerm1Equiv_apply_inr, mpcEqMat_inr, blockSubDiagMat_apply]
  by_cases h : k = j <;> simp [h, eq_comm, Matrix.one_apply]

/-- In Case 2 (`P₂`), the left block of `A_e P₂` has diagonal `(-B_{u,e}, -A_{x,e}, ..., -A_{x,e})`
and superdiagonal `(I, ..., I)`. -/
theorem eqMatLeftBlock_perm2 {T nx mi : ℕ} (P : MPCProblem T nx nx mi) :
    eqMatLeftBlock P (sparseQRPerm2Equiv T nx) =
      blockSuperDiagMat (fun k ↦ if k.1 = 0 then -P.bUe else -P.aXe) (fun _ ↦ 1) := by
  rcases T with _ | m
  · ext ⟨k, _⟩; exact Fin.elim0 k
  · ext ⟨k, a⟩ ⟨j, b⟩
    rw [eqMatLeftBlock_apply, blockSuperDiagMat_apply]
    induction j using Fin.cases with
    | zero =>
      rw [sparseQRPerm2Equiv_apply_inl_zero, mpcEqMat_inl]
      induction k using Fin.cases <;> simp [Fin.succ_ne_zero, Ne.symm (Fin.succ_ne_zero _)]
    | succ l =>
      rw [sparseQRPerm2Equiv_apply_inl_succ, mpcEqMat_inr]
      have hne : l.castSucc ≠ l.succ := (Fin.castSucc_lt_succ (i := l)).ne
      by_cases hk1 : k = l.castSucc
      · subst hk1; simp [hne, Matrix.one_apply]
      · by_cases hk2 : k = l.succ
        · subst hk2; simp [hne, Fin.val_succ]
        · have h1 : l.1 + 1 ≠ k.1 := fun h ↦
            hk2 (Fin.ext (by simpa [Fin.val_succ] using h.symm))
          have h2 : k.1 ≠ l.1 := fun h ↦
            hk1 (Fin.ext (by simpa [Fin.val_castSucc] using h))
          simp [hk2, Ne.symm hk1, h1, h2]

/-- In Case 2 (`P₂`) for `T = m + 1`, the right block `D` has `-B_{u,e}` at subdiagonal entries
`(l.succ, l.castSucc)` and `I` in the last diagonal block `(Fin.last m, Fin.last m)`. -/
theorem eqMatRightBlock_perm2_succ {m nx mi : ℕ} (P : MPCProblem (m + 1) nx nx mi)
    (k j : Fin (m + 1)) (a b : Fin nx) :
    eqMatRightBlock P (sparseQRPerm2Equiv (m + 1) nx) (k, a) (j, b) =
      if j = Fin.last m then
        if k = j then (1 : Matrix (Fin nx) (Fin nx) ℝ) a b else 0
      else if j.1 + 1 = k.1 then -P.bUe a b else 0 := by
  rw [eqMatRightBlock_apply]
  induction j using Fin.lastCases with
  | last =>
    rw [sparseQRPerm2Equiv_apply_inr_last, mpcEqMat_inr]
    by_cases hk : k = Fin.last m
    · subst hk; simp [Matrix.one_apply]
    · have hne : m + 1 ≠ k.1 := by have := k.isLt; omega
      simp [hk, Ne.symm hk, hne]
  | cast l =>
    rw [sparseQRPerm2Equiv_apply_inr_castSucc, mpcEqMat_inl]
    have hnl : l.castSucc ≠ Fin.last m := Fin.ne_of_lt (Fin.castSucc_lt_last l)
    have hsucc : l.succ = k ↔ l.castSucc.1 + 1 = k.1 := by
      simp [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    simp [hnl, hsucc]

/-- In Case 3 (`P₃`), the left block of `A_e P₃` has diagonal `(I, ..., I)` and subdiagonal
`(-A_{x,e}, ..., -A_{x,e})`. -/
theorem eqMatLeftBlock_perm3 {T nx mi : ℕ} (P : MPCProblem T nx nx mi) :
    eqMatLeftBlock P (sparseQRPerm3Equiv T nx) = blockSubDiagMat (fun _ ↦ 1) (fun _ ↦ -P.aXe) := by
  ext ⟨k, a⟩ ⟨j, b⟩
  rw [eqMatLeftBlock_apply, sparseQRPerm3Equiv_apply_inl, mpcEqMat_inr, blockSubDiagMat_apply]
  by_cases h : k = j <;> simp [h, eq_comm, Matrix.one_apply]

/-- In Case 3 (`P₃`), the right block `D` of `A_e P₃` is `diag(-B_{u,e}, ..., -B_{u,e})`. -/
theorem eqMatRightBlock_perm3 {T nx mi : ℕ} (P : MPCProblem T nx nx mi) :
    eqMatRightBlock P (sparseQRPerm3Equiv T nx) = blockDiagMat fun _ ↦ -P.bUe := by
  ext ⟨k, a⟩ ⟨j, b⟩
  rw [eqMatRightBlock_apply, sparseQRPerm3Equiv_apply_inr, mpcEqMat_inl, blockDiagMat_apply]
  by_cases h : k = j <;> simp [h, eq_comm]

/-- In Case 3 (`P₃`), the left block of `A_e P₃` unconditionally has determinant `1`. -/
theorem det_eqMatLeftBlock_perm3 {T nx mi : ℕ} (P : MPCProblem T nx nx mi) :
    (eqMatLeftBlock P (sparseQRPerm3Equiv T nx)).det = 1 := by
  rw [← Matrix.det_reindex_self finProdFinEquiv (eqMatLeftBlock P (sparseQRPerm3Equiv T nx))]
  have htri : ((eqMatLeftBlock P (sparseQRPerm3Equiv T nx)).reindex
      finProdFinEquiv finProdFinEquiv).IsLowerTriangular := by
    intro i j hij
    obtain ⟨⟨ki, ai⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨kj, aj⟩, rfl⟩ := finProdFinEquiv.surjective j
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
      Equiv.symm_apply_apply, eqMatLeftBlock_perm3, blockSubDiagMat_apply]
    rcases finProdFinEquiv_lt_iff.mp hij with hlt | ⟨heq, hlt⟩
    · have hne : ki ≠ kj := fun h ↦ hlt.ne (congrArg Fin.val h)
      have hnsucc : kj.1 + 1 ≠ ki.1 := by omega
      simp [hne, hnsucc]
    · subst heq; simp [hlt.ne]
  rw [Matrix.det_of_isLowerTriangular _ htri]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  obtain ⟨⟨k, a⟩, rfl⟩ := finProdFinEquiv.surjective i
  simp [Matrix.reindex_apply, Matrix.submatrix_apply, eqMatLeftBlock_perm3]

/-- In Case 3 (`P₃`), the left block of `A_e P₃` is unconditionally invertible. -/
theorem isUnit_eqMatLeftBlock_perm3 {T nx mi : ℕ} (P : MPCProblem T nx nx mi) :
    IsUnit (eqMatLeftBlock P (sparseQRPerm3Equiv T nx)) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_eqMatLeftBlock_perm3]; exact isUnit_one

end BlockStructure

/-! ### 3. Repaired Sparse QR Factorizations (Cases 1–3) and Unified Selector -/

section SparseQRFactorizations

/-- Repaired Case 1 orthogonal factor `Q₁ = diag(-Q_{u,e}, ..., -Q_{u,e})`. -/
def sparseQRCase1Q (T : ℕ) {nx : ℕ} (qUe : Matrix (Fin nx) (Fin nx) ℝ) :
    Matrix (Fin T × Fin nx) (Fin T × Fin nx) ℝ := blockDiagMat fun _ ↦ -qUe

/-- Definitional unfolding of `sparseQRCase1Q`. -/
theorem sparseQRCase1Q_def (T : ℕ) {nx : ℕ} (qUe : Matrix (Fin nx) (Fin nx) ℝ) :
    sparseQRCase1Q T qUe = blockDiagMat fun _ ↦ -qUe := by rfl

/-- Repaired Case 1 upper-triangular factor `R₁ = diag(R_{u,e}, ..., R_{u,e})`. -/
def sparseQRCase1R (T : ℕ) {nx : ℕ} (rUe : Matrix (Fin nx) (Fin nx) ℝ) :
    Matrix (Fin T × Fin nx) (Fin T × Fin nx) ℝ := blockDiagMat fun _ ↦ rUe

/-- Definitional unfolding of `sparseQRCase1R`. -/
theorem sparseQRCase1R_def (T : ℕ) {nx : ℕ} (rUe : Matrix (Fin nx) (Fin nx) ℝ) :
    sparseQRCase1R T rUe = blockDiagMat fun _ ↦ rUe := by rfl

private lemma sparseQRCase1R_eq_blockSuperDiag (T : ℕ) {nx : ℕ} (rUe : Matrix (Fin nx) (Fin nx) ℝ) :
    sparseQRCase1R T rUe = blockSuperDiagMat (fun _ ↦ rUe) 0 := by
  ext ⟨k, a⟩ ⟨j, b⟩; by_cases h : k = j <;> simp [sparseQRCase1R_def, h]

/-- `sparseQRCase1Q T qUe` is orthogonal whenever `qUe` is orthogonal. -/
theorem sparseQRCase1Q_mem_unitaryGroup (T : ℕ) {nx : ℕ} {qUe : Matrix (Fin nx) (Fin nx) ℝ}
    (hq : qUe ∈ Matrix.unitaryGroup (Fin nx) ℝ) :
    sparseQRCase1Q T qUe ∈ Matrix.unitaryGroup (Fin T × Fin nx) ℝ := by
  rw [sparseQRCase1Q_def]
  exact blockDiagMat_mem_unitaryGroup fun _ ↦ neg_mem_unitaryGroup hq

/-- `sparseQRCase1R T rUe` is upper triangular (under `finProdFinEquiv`) whenever `rUe` is upper
triangular. -/
theorem sparseQRCase1R_isUpperTriangular (T : ℕ) {nx : ℕ} {rUe : Matrix (Fin nx) (Fin nx) ℝ}
    (hr : rUe.IsUpperTriangular) :
    ((sparseQRCase1R T rUe).reindex finProdFinEquiv finProdFinEquiv).IsUpperTriangular := by
  rw [sparseQRCase1R_eq_blockSuperDiag]
  exact isUpperTriangular_reindex_blockSuperDiagMat_aux fun _ ↦ hr

/-- `sparseQRCase1R T rUe` has strictly positive diagonal entries whenever `rUe` does. -/
theorem sparseQRCase1R_diag_pos (T : ℕ) {nx : ℕ} {rUe : Matrix (Fin nx) (Fin nx) ℝ}
    (hpos : ∀ i, 0 < rUe i i) (idx : Fin T × Fin nx) : 0 < sparseQRCase1R T rUe idx idx := by
  rcases idx with ⟨k, a⟩; simp [sparseQRCase1R_def, hpos a]

/-- `sparseQRCase1R T rUe` is invertible when `rUe` is upper triangular with positive diagonal. -/
theorem sparseQRCase1R_isUnit (T : ℕ) {nx : ℕ} {rUe : Matrix (Fin nx) (Fin nx) ℝ}
    (hr : rUe.IsUpperTriangular) (hpos : ∀ i, 0 < rUe i i) : IsUnit (sparseQRCase1R T rUe) := by
  rw [sparseQRCase1R_eq_blockSuperDiag]
  exact isUnit_blockSuperDiagMat_of_posDiag (fun _ ↦ hr) (fun _ ↦ hpos)

/-- Exact Case 1 factorization identity `eqMatLeftBlock P (sparseQRPerm1Equiv T nx) = Q₁ * R₁`
given `P.bUe = qUe * rUe`. -/
theorem eqMatLeftBlock_perm1_eq_sparseQRCase1 {T nx mi : ℕ} (P : MPCProblem T nx nx mi)
    {qUe rUe : Matrix (Fin nx) (Fin nx) ℝ} (hb : P.bUe = qUe * rUe) :
    eqMatLeftBlock P (sparseQRPerm1Equiv T nx) =
      sparseQRCase1Q T qUe * sparseQRCase1R T rUe := by
  rw [eqMatLeftBlock_perm1, sparseQRCase1Q_def, sparseQRCase1R_def, blockDiagMat_mul_blockDiagMat]
  simp [hb]

/-- Repaired Case 2 orthogonal factor `Q₂ = diag(-Q_{u,e}, -Q_{x,e}, ..., -Q_{x,e})`. -/
def sparseQRCase2Q (T : ℕ) {nx : ℕ} (qUe qXe : Matrix (Fin nx) (Fin nx) ℝ) :
    Matrix (Fin T × Fin nx) (Fin T × Fin nx) ℝ :=
  blockDiagMat fun k ↦ if k.1 = 0 then -qUe else -qXe

/-- Definitional unfolding of `sparseQRCase2Q`. -/
theorem sparseQRCase2Q_def (T : ℕ) {nx : ℕ} (qUe qXe : Matrix (Fin nx) (Fin nx) ℝ) :
    sparseQRCase2Q T qUe qXe = blockDiagMat fun k ↦ if k.1 = 0 then -qUe else -qXe := by rfl

/-- Repaired Case 2 upper-triangular factor `R₂` with diagonal `(R_{u,e}, R_{x,e}, ..., R_{x,e})`
and superdiagonal `(-Q_{u,e}ᵀ, -Q_{x,e}ᵀ, ..., -Q_{x,e}ᵀ)`. -/
def sparseQRCase2R (T : ℕ) {nx : ℕ} (qUe rUe qXe rXe : Matrix (Fin nx) (Fin nx) ℝ) :
    Matrix (Fin T × Fin nx) (Fin T × Fin nx) ℝ :=
  blockSuperDiagMat (fun k ↦ if k.1 = 0 then rUe else rXe)
    (fun k ↦ if k.1 = 0 then -qUeᵀ else -qXeᵀ)

/-- Definitional unfolding of `sparseQRCase2R`. -/
theorem sparseQRCase2R_def (T : ℕ) {nx : ℕ} (qUe rUe qXe rXe : Matrix (Fin nx) (Fin nx) ℝ) :
    sparseQRCase2R T qUe rUe qXe rXe =
      blockSuperDiagMat (fun k ↦ if k.1 = 0 then rUe else rXe)
        (fun k ↦ if k.1 = 0 then -qUeᵀ else -qXeᵀ) := by rfl

/-- `sparseQRCase2Q T qUe qXe` is orthogonal whenever `qUe` and `qXe` are orthogonal. -/
theorem sparseQRCase2Q_mem_unitaryGroup (T : ℕ) {nx : ℕ}
    {qUe qXe : Matrix (Fin nx) (Fin nx) ℝ}
    (hqu : qUe ∈ Matrix.unitaryGroup (Fin nx) ℝ)
    (hqx : qXe ∈ Matrix.unitaryGroup (Fin nx) ℝ) :
    sparseQRCase2Q T qUe qXe ∈ Matrix.unitaryGroup (Fin T × Fin nx) ℝ := by
  rw [sparseQRCase2Q_def]
  refine blockDiagMat_mem_unitaryGroup fun k ↦ ?_
  split_ifs <;> exact neg_mem_unitaryGroup (by assumption)

/-- `sparseQRCase2R T qUe rUe qXe rXe` is upper triangular (under `finProdFinEquiv`) whenever
`rUe` and `rXe` are upper triangular. -/
theorem sparseQRCase2R_isUpperTriangular (T : ℕ) {nx : ℕ}
    {qUe rUe qXe rXe : Matrix (Fin nx) (Fin nx) ℝ}
    (hru : rUe.IsUpperTriangular) (hrx : rXe.IsUpperTriangular) :
    ((sparseQRCase2R T qUe rUe qXe rXe).reindex
      finProdFinEquiv finProdFinEquiv).IsUpperTriangular := by
  rw [sparseQRCase2R_def]
  refine isUpperTriangular_reindex_blockSuperDiagMat_aux fun k ↦ ?_; split_ifs <;> assumption

/-- `sparseQRCase2R` has strictly positive diagonal entries whenever `rUe` and `rXe` do. -/
theorem sparseQRCase2R_diag_pos (T : ℕ) {nx : ℕ}
    {qUe rUe qXe rXe : Matrix (Fin nx) (Fin nx) ℝ}
    (hupos : ∀ i, 0 < rUe i i) (hxpos : ∀ i, 0 < rXe i i) (idx : Fin T × Fin nx) :
    0 < sparseQRCase2R T qUe rUe qXe rXe idx idx := by
  rcases idx with ⟨k, a⟩
  rw [sparseQRCase2R_def, blockSuperDiagMat_apply]; simp only [↓reduceIte]
  split_ifs <;> [exact hupos a; exact hxpos a]

/-- `sparseQRCase2R` is invertible when `rUe` and `rXe` are upper triangular with positive
diagonal. -/
theorem sparseQRCase2R_isUnit (T : ℕ) {nx : ℕ}
    {qUe rUe qXe rXe : Matrix (Fin nx) (Fin nx) ℝ}
    (hru : rUe.IsUpperTriangular) (hupos : ∀ i, 0 < rUe i i)
    (hrx : rXe.IsUpperTriangular) (hxpos : ∀ i, 0 < rXe i i) :
    IsUnit (sparseQRCase2R T qUe rUe qXe rXe) := by
  rw [sparseQRCase2R_def]
  refine isUnit_blockSuperDiagMat_of_posDiag (fun k ↦ ?_) (fun k a ↦ ?_)
  · split_ifs <;> assumption
  · split_ifs <;> [exact hupos a; exact hxpos a]

/-- Exact Case 2 factorization identity `eqMatLeftBlock P (sparseQRPerm2Equiv T nx) = Q₂ * R₂`
for orthogonal `qUe`, `qXe` factoring `P.bUe = qUe * rUe` and `P.aXe = qXe * rXe`. -/
theorem eqMatLeftBlock_perm2_eq_sparseQRCase2 {T nx mi : ℕ} (P : MPCProblem T nx nx mi)
    {qUe rUe qXe rXe : Matrix (Fin nx) (Fin nx) ℝ}
    (hqu : qUe ∈ Matrix.unitaryGroup (Fin nx) ℝ)
    (hqx : qXe ∈ Matrix.unitaryGroup (Fin nx) ℝ)
    (hb : P.bUe = qUe * rUe) (ha : P.aXe = qXe * rXe) :
    eqMatLeftBlock P (sparseQRPerm2Equiv T nx) =
      sparseQRCase2Q T qUe qXe * sparseQRCase2R T qUe rUe qXe rXe := by
  rw [eqMatLeftBlock_perm2, sparseQRCase2Q_def, sparseQRCase2R_def,
    blockDiagMat_mul_blockSuperDiagMat]
  congr 1
  · funext k; split_ifs <;> simp [hb, ha]
  · funext k; split_ifs <;> simp [unitaryGroup_mul_transpose_self hqu,
      unitaryGroup_mul_transpose_self hqx]

private lemma exists_square_qr_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : IsUnit A) :
    ∃ Q R : Matrix (Fin n) (Fin n) ℝ,
      Q ∈ Matrix.unitaryGroup (Fin n) ℝ ∧ R.IsUpperTriangular ∧ (∀ i, 0 < R i i) ∧
      A = Q * R := by
  obtain ⟨Q, hQ, R, hR_trap, hR_diag, hfac⟩ := Matrix.exists_qr_factorization A
  have hR_tri : R.IsUpperTriangular := Matrix.isUpperTrapezoidal_iff_isUpperTriangular.mp hR_trap
  have hR_eq : star Q * A = R := by
    rw [hfac, ← Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff'.mp hQ, Matrix.one_mul]
  have hQ_star_unit : IsUnit (star Q) :=
    ⟨⟨star Q, Q, Matrix.mem_unitaryGroup_iff'.mp hQ, Matrix.mem_unitaryGroup_iff.mp hQ⟩, rfl⟩
  have hR_det : R.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det R).mp (hR_eq ▸ hQ_star_unit.mul hA)).ne_zero
  rw [Matrix.det_of_isUpperTriangular hR_tri] at hR_det
  exact ⟨Q, R, hQ, hR_tri, fun i ↦ lt_of_le_of_ne (hR_diag i i rfl)
    ((Finset.prod_ne_zero_iff.mp hR_det) i (Finset.mem_univ i)).symm, hfac⟩

/-- Existence of an orthogonal and positive-diagonal upper-triangular QR factorization of the
Case 3 left block `eqMatLeftBlock P (sparseQRPerm3Equiv T nx)`, unconditionally via Householder
QR. -/
theorem exists_sparseQRCase3 {T nx mi : ℕ} (P : MPCProblem T nx nx mi) :
    ∃ Q R : Matrix (Fin T × Fin nx) (Fin T × Fin nx) ℝ,
      Q ∈ Matrix.unitaryGroup (Fin T × Fin nx) ℝ ∧
      Q.reindex finProdFinEquiv finProdFinEquiv ∈ Matrix.unitaryGroup (Fin (T * nx)) ℝ ∧
      (R.reindex finProdFinEquiv finProdFinEquiv).IsUpperTriangular ∧
      (∀ idx, 0 < R idx idx) ∧ IsUnit R ∧
      eqMatLeftBlock P (sparseQRPerm3Equiv T nx) = Q * R := by
  obtain ⟨Qf, Rf, hQf, hRf_tri, hRf_pos, hL_fac⟩ := exists_square_qr_of_isUnit
    ((isUnit_reindex_iff finProdFinEquiv _).mpr (isUnit_eqMatLeftBlock_perm3 P))
  let Q := Qf.reindex finProdFinEquiv.symm finProdFinEquiv.symm
  let R := Rf.reindex finProdFinEquiv.symm finProdFinEquiv.symm
  have hQ_re : Q.reindex finProdFinEquiv finProdFinEquiv = Qf := by
    ext i j; dsimp only [Q]; simp only [Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, Equiv.apply_symm_apply]
  have hR_re : R.reindex finProdFinEquiv finProdFinEquiv = Rf := by
    ext i j; dsimp only [R]; simp only [Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_symm, Equiv.apply_symm_apply]
  have hQ_mem : Q ∈ Matrix.unitaryGroup (Fin T × Fin nx) ℝ := by
    rw [← mem_unitaryGroup_reindex_finProdFinEquiv_iff, hQ_re]; exact hQf
  have hR_unit : IsUnit R := by
    rw [← isUnit_reindex_iff finProdFinEquiv, hR_re, Matrix.isUnit_iff_isUnit_det,
      Matrix.det_of_isUpperTriangular hRf_tri, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hRf_pos i).ne'
  have hfac : eqMatLeftBlock P (sparseQRPerm3Equiv T nx) = Q * R := by
    let e := Matrix.reindexAlgEquiv ℝ ℝ (finProdFinEquiv : Fin T × Fin nx ≃ Fin (T * nx))
    apply e.injective; rw [map_mul]
    change _ = Q.reindex finProdFinEquiv finProdFinEquiv * R.reindex finProdFinEquiv finProdFinEquiv
    rw [hQ_re, hR_re]; exact hL_fac
  exact ⟨Q, R, hQ_mem, hQ_re ▸ hQf, hR_re ▸ hRf_tri,
    fun idx ↦ by simpa [R] using hRf_pos (finProdFinEquiv idx), hR_unit, hfac⟩

/-- Threshold-10 selector among the three column-permutation equivalences `P₁, P₂, P₃` from
upper-triangular QR factors `rUe` and `rXe` of `B_{u,e}` and `A_{x,e}`. -/
noncomputable def selectSparseQRPerm (T nx : ℕ) (rUe rXe : Matrix (Fin nx) (Fin nx) ℝ) :
    (Fin T × Fin nx) ⊕ (Fin T × Fin nx) ≃ MPCVarIdx T nx nx :=
  if approxCondRatio rUe < qrCondThreshold then sparseQRPerm1Equiv T nx
  else if approxCondRatio rXe < qrCondThreshold then sparseQRPerm2Equiv T nx
  else sparseQRPerm3Equiv T nx

/-- Definitional unfolding of `selectSparseQRPerm`. -/
theorem selectSparseQRPerm_def (T nx : ℕ) (rUe rXe : Matrix (Fin nx) (Fin nx) ℝ) :
    selectSparseQRPerm T nx rUe rXe =
      if approxCondRatio rUe < qrCondThreshold then sparseQRPerm1Equiv T nx
      else if approxCondRatio rXe < qrCondThreshold then sparseQRPerm2Equiv T nx
      else sparseQRPerm3Equiv T nx := by rfl

/-- When `approxCondRatio rUe < qrCondThreshold`, `selectSparseQRPerm` chooses `P₁`. -/
theorem selectSparseQRPerm_case1 (T nx : ℕ) {rUe rXe : Matrix (Fin nx) (Fin nx) ℝ}
    (h1 : approxCondRatio rUe < qrCondThreshold) :
    selectSparseQRPerm T nx rUe rXe = sparseQRPerm1Equiv T nx := by
  simp [selectSparseQRPerm_def, h1]

/-- When `qrCondThreshold ≤ approxCondRatio rUe` and `approxCondRatio rXe < qrCondThreshold`,
`selectSparseQRPerm` chooses `P₂`. -/
theorem selectSparseQRPerm_case2 (T nx : ℕ) {rUe rXe : Matrix (Fin nx) (Fin nx) ℝ}
    (h1 : qrCondThreshold ≤ approxCondRatio rUe) (h2 : approxCondRatio rXe < qrCondThreshold) :
    selectSparseQRPerm T nx rUe rXe = sparseQRPerm2Equiv T nx := by
  simp [selectSparseQRPerm_def, not_lt_of_ge h1, h2]

/-- When both approximate condition ratios meet or exceed `qrCondThreshold`, `selectSparseQRPerm`
chooses `P₃`. -/
theorem selectSparseQRPerm_case3 (T nx : ℕ) {rUe rXe : Matrix (Fin nx) (Fin nx) ℝ}
    (h1 : qrCondThreshold ≤ approxCondRatio rUe) (h2 : qrCondThreshold ≤ approxCondRatio rXe) :
    selectSparseQRPerm T nx rUe rXe = sparseQRPerm3Equiv T nx := by
  simp [selectSparseQRPerm_def, not_lt_of_ge h1, not_lt_of_ge h2]

/-- Unified Case 1/2/3 sparse QR factorization under `qrCondThreshold = 10` whenever `P.bUe` and
`P.aXe` are invertible. -/
theorem exists_sparseQR_selected {T nx mi : ℕ} (P : MPCProblem T nx nx mi)
    (hb : IsUnit P.bUe) (ha : IsUnit P.aXe) :
    ∃ (qUe rUe qXe rXe : Matrix (Fin nx) (Fin nx) ℝ),
      qUe ∈ Matrix.unitaryGroup (Fin nx) ℝ ∧ rUe.IsUpperTriangular ∧ (∀ i, 0 < rUe i i) ∧
      P.bUe = qUe * rUe ∧
      qXe ∈ Matrix.unitaryGroup (Fin nx) ℝ ∧ rXe.IsUpperTriangular ∧ (∀ i, 0 < rXe i i) ∧
      P.aXe = qXe * rXe ∧
      ∃ (Q R : Matrix (Fin T × Fin nx) (Fin T × Fin nx) ℝ),
        Q ∈ Matrix.unitaryGroup (Fin T × Fin nx) ℝ ∧
        Q.reindex finProdFinEquiv finProdFinEquiv ∈ Matrix.unitaryGroup (Fin (T * nx)) ℝ ∧
        (R.reindex finProdFinEquiv finProdFinEquiv).IsUpperTriangular ∧
        (∀ idx, 0 < R idx idx) ∧ IsUnit R ∧
        eqMatLeftBlock P (selectSparseQRPerm T nx rUe rXe) = Q * R ∧
        (approxCondRatio rUe < qrCondThreshold →
          Q = sparseQRCase1Q T qUe ∧ R = sparseQRCase1R T rUe) ∧
        (qrCondThreshold ≤ approxCondRatio rUe →
          approxCondRatio rXe < qrCondThreshold →
          Q = sparseQRCase2Q T qUe qXe ∧ R = sparseQRCase2R T qUe rUe qXe rXe) := by
  obtain ⟨qUe, rUe, hqu, hru, hupos, hbu⟩ := exists_square_qr_of_isUnit hb
  obtain ⟨qXe, rXe, hqx, hrx, hxpos, hax⟩ := exists_square_qr_of_isUnit ha
  refine ⟨qUe, rUe, qXe, rXe, hqu, hru, hupos, hbu, hqx, hrx, hxpos, hax, ?_⟩
  by_cases hc1 : approxCondRatio rUe < qrCondThreshold
  · refine ⟨sparseQRCase1Q T qUe, sparseQRCase1R T rUe,
      sparseQRCase1Q_mem_unitaryGroup T hqu,
      mem_unitaryGroup_reindex_finProdFinEquiv_iff.mpr (sparseQRCase1Q_mem_unitaryGroup T hqu),
      sparseQRCase1R_isUpperTriangular T hru, sparseQRCase1R_diag_pos T hupos,
      sparseQRCase1R_isUnit T hru hupos, ?_, fun _ ↦ ⟨rfl, rfl⟩, fun hge _ ↦ ?_⟩
    · rw [selectSparseQRPerm_case1 T nx hc1]; exact eqMatLeftBlock_perm1_eq_sparseQRCase1 P hbu
    · exact absurd hc1 (not_lt_of_ge hge)
  · have hge1 : qrCondThreshold ≤ approxCondRatio rUe := le_of_not_gt hc1
    by_cases hc2 : approxCondRatio rXe < qrCondThreshold
    · refine ⟨sparseQRCase2Q T qUe qXe, sparseQRCase2R T qUe rUe qXe rXe,
        sparseQRCase2Q_mem_unitaryGroup T hqu hqx,
        mem_unitaryGroup_reindex_finProdFinEquiv_iff.mpr
          (sparseQRCase2Q_mem_unitaryGroup T hqu hqx),
        sparseQRCase2R_isUpperTriangular T hru hrx, sparseQRCase2R_diag_pos T hupos hxpos,
        sparseQRCase2R_isUnit T hru hupos hrx hxpos, ?_, fun hlt ↦ ?_, fun _ _ ↦ ⟨rfl, rfl⟩⟩
      · rw [selectSparseQRPerm_case2 T nx hge1 hc2]
        exact eqMatLeftBlock_perm2_eq_sparseQRCase2 P hqu hqx hbu hax
      · exact absurd hlt (not_lt_of_ge hge1)
    · have hge2 : qrCondThreshold ≤ approxCondRatio rXe := le_of_not_gt hc2
      obtain ⟨Q₃, R₃, hQ₃, hQ₃_re, hR₃_tri, hR₃_pos, hR₃_unit, hfac₃⟩ := exists_sparseQRCase3 P
      refine ⟨Q₃, R₃, hQ₃, hQ₃_re, hR₃_tri, hR₃_pos, hR₃_unit, ?_, fun hlt ↦ ?_, fun _ hlt ↦ ?_⟩
      · rw [selectSparseQRPerm_case3 T nx hge1 hge2]; exact hfac₃
      · exact absurd hlt (not_lt_of_ge hge1)
      · exact absurd hlt (not_lt_of_ge hge2)

end SparseQRFactorizations

end Papers.arxiv_2109_03338
