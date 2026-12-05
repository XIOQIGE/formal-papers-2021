module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Heiland and Benjamin Unger,
   "Identification of linear time-invariant systems with Dynamic Mode Decomposition",
   arXiv:2109.06765 (HeiU21-ArXiv.tex), https://arxiv.org/abs/2109.06765.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import PaperLib.LinearAlgebra.KalmanObservability.Decomposition
public import Papers.arxiv_2109_06765.TrimmedSvdInvariance

/-!
# Discrete-Time DMD Realization, Controllability Equivalence, and Exact Subspace Recovery

Formalization of Section 3.2 (`\eqref{eqn:discreteSystem}`, Proposition 3.5
``, Remark 3.6 ``,
Theorem 3.7 ``, and Remark 3.8) of Jan Heiland and Benjamin Unger,
*Identification of linear time-invariant systems with Dynamic Mode Decomposition*
(`arXiv:2109.06765`, `HeiU21-ArXiv.tex`).

## Main declarations

- **Discrete-time trajectories and DMD realization**:
  `Papers.arxiv_2109_06765.IsDiscreteTrajectory`,
  `Papers.arxiv_2109_06765.discreteTrajectory`,
  `Papers.arxiv_2109_06765.isDiscreteTrajectory_discreteTrajectory`,
  `Papers.arxiv_2109_06765.IsDiscreteTrajectory.eq_pow_mulVec`,
  `Papers.arxiv_2109_06765.IsDiscreteTrajectory.snapshotMatrixZ_eq`,
  `Papers.arxiv_2109_06765.dmdMatrix_eq_mul_mul_pinv`,
  `Papers.arxiv_2109_06765.dmdMatrix_eq_mul_mul_transpose_of_isTrimmedSVD`,
  `Papers.arxiv_2109_06765.transpose_mulVec_eq_zero_iff_orthogonal_range`,
  `Papers.arxiv_2109_06765.dmdMatrix_mulVec_eq_zero_of_orthogonal`,
  `Papers.arxiv_2109_06765.dmdMatrix_pow_succ_mulVec_eq_zero_of_orthogonal`.
- **Full-rank identification and controllability equivalence**:
  `Papers.arxiv_2109_06765.dmdMatrix_eq_of_rank_eq`,
  `Papers.arxiv_2109_06765.rank_snapshotMatrixX_eq_iff_controllable`.
- **Exact DMD on invariant subspaces**:
  `Papers.arxiv_2109_06765.mulVec_dmdMatrix_eq_of_mem_range`,
  `Papers.arxiv_2109_06765.dmd_invariant_iff_matrix_invariant`,
  `Papers.arxiv_2109_06765.range_snapshotMatrixX_eq_span`,
  `Papers.arxiv_2109_06765.range_snapshotMatrixX_invariant_of_rank_eq`,
  `Papers.arxiv_2109_06765.range_snapshotMatrixX_invariant_of_span_eq`,
  `Papers.arxiv_2109_06765.exactDMD_of_mem_range`,
  `Papers.arxiv_2109_06765.exactDMD_one_iff_mem_range`,
  `Papers.arxiv_2109_06765.exactDMD_iff_mem_range`.

## Source correspondence

- `HeiU21-ArXiv.tex`, Section 3.2 (`lines 554–633`):
  - `\eqref{eqn:discreteSystem}`: `IsDiscreteTrajectory`, `discreteTrajectory`.
  - Proposition 3.5 (``):
    `dmdMatrix_eq_mul_mul_transpose_of_isTrimmedSVD`, `dmdMatrix_mulVec_eq_zero_of_orthogonal`.
  - Remark 3.6 (``): `dmdMatrix_eq_of_rank_eq`,
    `rank_snapshotMatrixX_eq_iff_controllable`.
  - Theorem 3.7 (``): `exactDMD_of_mem_range`, `exactDMD_one_iff_mem_range`,
    `exactDMD_iff_mem_range`.
  - Remark 3.8 (`lines 622–633`): `dmd_invariant_iff_matrix_invariant`,
    `range_snapshotMatrixX_invariant_of_rank_eq`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_06765

open scoped Matrix

/-! ### 1. Discrete-Time Trajectories and DMD Realization -/

section DiscreteTrajectory

/-- Predicate stating that `x : Fin (m + 1) → Fin n → ℝ` evolves by `x (i + 1) = A *ᵥ x i`. -/
def IsDiscreteTrajectory {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin (m + 1) → Fin n → ℝ) : Prop :=
  ∀ i : Fin m, x i.succ = A *ᵥ x i.castSucc

/-- Definitional equivalence for `IsDiscreteTrajectory`. -/
theorem isDiscreteTrajectory_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin (m + 1) → Fin n → ℝ) :
    IsDiscreteTrajectory A x ↔ ∀ i : Fin m, x i.succ = A *ᵥ x i.castSucc :=
  Iff.rfl

/-- Characterization of `IsDiscreteTrajectory`. -/
@[simp, grind =]
theorem isDiscreteTrajectory_iff {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin (m + 1) → Fin n → ℝ} :
    IsDiscreteTrajectory A x ↔ ∀ i : Fin m, x i.succ = A *ᵥ x i.castSucc :=
  Iff.rfl

/-- Discrete-time linear trajectory `i ↦ A ^ (i : ℕ) *ᵥ x₀` starting at `x₀`. -/
def discreteTrajectory {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ) :
    Fin (m + 1) → Fin n → ℝ :=
  fun i ↦ A ^ (i : ℕ) *ᵥ x₀

/-- Definitional equation for `discreteTrajectory`. -/
theorem discreteTrajectory_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ) :
    discreteTrajectory (m := m) A x₀ = fun i : Fin (m + 1) ↦ A ^ (i : ℕ) *ᵥ x₀ :=
  rfl

/-- Entrywise evaluation of `discreteTrajectory`. -/
@[simp, grind =]
theorem discreteTrajectory_apply {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ)
    (i : Fin (m + 1)) : discreteTrajectory A x₀ i = A ^ (i : ℕ) *ᵥ x₀ :=
  rfl

/-- The canonical trajectory `discreteTrajectory A x₀` satisfies `IsDiscreteTrajectory A`. -/
theorem isDiscreteTrajectory_discreteTrajectory {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (x₀ : Fin n → ℝ) : IsDiscreteTrajectory A (discreteTrajectory (m := m) A x₀) := by
  rw [isDiscreteTrajectory_iff]
  intro i
  simp [pow_succ', Matrix.mulVec_mulVec]

/-- Every discrete trajectory `x` of `A` satisfies `x i = A ^ (i : ℕ) *ᵥ x 0`. -/
theorem IsDiscreteTrajectory.eq_pow_mulVec {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin (m + 1) → Fin n → ℝ} (hx : IsDiscreteTrajectory A x) :
    ∀ i : Fin (m + 1), x i = A ^ (i : ℕ) *ᵥ x 0 := by
  intro i
  induction i using Fin.induction with
  | zero => simp [Matrix.one_mulVec]
  | succ j ih => rw [hx j, ih, Fin.val_succ, pow_succ', Matrix.mulVec_mulVec, Fin.val_castSucc]

/-- For a discrete trajectory `x` of `A`, `snapshotMatrixZ x = A * snapshotMatrixX x`. -/
theorem IsDiscreteTrajectory.snapshotMatrixZ_eq {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin (m + 1) → Fin n → ℝ} (hx : IsDiscreteTrajectory A x) :
    snapshotMatrixZ x = A * snapshotMatrixX x := by
  ext i j
  rw [snapshotMatrixZ_apply, hx j, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun k _ ↦ by rw [snapshotMatrixX_apply]

/-- For a discrete trajectory `x` of `A`,
`dmdMatrix x = A * (snapshotMatrixX x * (snapshotMatrixX x).pinv)`. -/
theorem dmdMatrix_eq_mul_mul_pinv {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin (m + 1) → Fin n → ℝ} (hx : IsDiscreteTrajectory A x) :
    dmdMatrix x = A * (snapshotMatrixX x * (snapshotMatrixX x).pinv) := by
  rw [dmdMatrix_def, hx.snapshotMatrixZ_eq, Matrix.mul_assoc]

/-- Given a discrete trajectory `x` of `A` and a trimmed SVD `D` of `snapshotMatrixX x`,
the DMD matrix satisfies `dmdMatrix x = A * D.U * D.Uᵀ`. -/
theorem dmdMatrix_eq_mul_mul_transpose_of_isTrimmedSVD {n m r : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {x : Fin (m + 1) → Fin n → ℝ}
    {D : Matrix.CompactSVD n m r}
    (hx : IsDiscreteTrajectory A x) (hsvd : IsTrimmedSVD D (snapshotMatrixX x)) :
    dmdMatrix x = A * D.U * D.Uᵀ := by
  rw [dmdMatrix_eq_mul_mul_pinv hx, hsvd.mul_pinv_eq, Matrix.mul_assoc]

/-- Adjoint identity `dotProduct (M *ᵥ u) w = dotProduct u (Mᵀ *ᵥ w)`. -/
theorem dotProduct_mulVec_eq_dotProduct_transpose {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ)
    (u : Fin q → ℝ) (w : Fin p → ℝ) :
    dotProduct (M *ᵥ u) w = dotProduct u (Mᵀ *ᵥ w) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- A vector `w` lies in the kernel of `Mᵀ` if and only if it is orthogonal to every vector in the
column space `LinearMap.range M.mulVecLin`. -/
theorem transpose_mulVec_eq_zero_iff_orthogonal_range {p q : ℕ}
    (M : Matrix (Fin p) (Fin q) ℝ) (w : Fin p → ℝ) :
    Mᵀ *ᵥ w = 0 ↔ ∀ v ∈ LinearMap.range M.mulVecLin, dotProduct v w = 0 := by
  constructor
  · rintro hw _ ⟨u, rfl⟩
    rw [Matrix.mulVecLin_apply, dotProduct_mulVec_eq_dotProduct_transpose, hw, dotProduct_zero]
  · intro hw
    ext j
    have hdot := hw _ (⟨Pi.single j (1 : ℝ), rfl⟩ : _ ∈ LinearMap.range M.mulVecLin)
    rw [Matrix.mulVecLin_apply, dotProduct_mulVec_eq_dotProduct_transpose] at hdot
    simpa [dotProduct, Pi.single_apply] using hdot

/-- Any vector `w` orthogonal to the column space `LinearMap.range (snapshotMatrixX x).mulVecLin`
is annihilated in a single step by `dmdMatrix x`: `dmdMatrix x *ᵥ w = 0`. -/
theorem dmdMatrix_mulVec_eq_zero_of_orthogonal {n m : ℕ} (x : Fin (m + 1) → Fin n → ℝ)
    {w : Fin n → ℝ}
    (hw : ∀ v ∈ LinearMap.range (snapshotMatrixX x).mulVecLin, dotProduct v w = 0) :
    dmdMatrix x *ᵥ w = 0 := by
  obtain ⟨D, hsvd⟩ := exists_isTrimmedSVD (snapshotMatrixX x)
  have hwU : D.Uᵀ *ᵥ w = 0 := (transpose_mulVec_eq_zero_iff_orthogonal_range D.U w).mpr
    fun v hv ↦ hw v (hsvd.range_mulVecLin_eq.symm ▸ hv)
  rw [dmdMatrix_def, hsvd.pinv_eq, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, hwU, Matrix.mulVec_zero, Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- Any vector `w` orthogonal to `LinearMap.range (snapshotMatrixX x).mulVecLin` is annihilated by
every positive power of `dmdMatrix x`: `dmdMatrix x ^ (i + 1) *ᵥ w = 0`. -/
theorem dmdMatrix_pow_succ_mulVec_eq_zero_of_orthogonal {n m : ℕ} (x : Fin (m + 1) → Fin n → ℝ)
    {w : Fin n → ℝ}
    (hw : ∀ v ∈ LinearMap.range (snapshotMatrixX x).mulVecLin, dotProduct v w = 0) (i : ℕ) :
    dmdMatrix x ^ (i + 1) *ᵥ w = 0 := by
  rw [pow_succ, ← Matrix.mulVec_mulVec, dmdMatrix_mulVec_eq_zero_of_orthogonal x hw,
    Matrix.mulVec_zero]

end DiscreteTrajectory

/-! ### 2. Full-Rank Identification and Controllability Equivalence -/

section FullRankAndControllability

/-- A full-row-rank matrix `X : Matrix (Fin n) (Fin m) ℝ` (`X.rank = n`) is a right inverse to its
Moore–Penrose pseudoinverse: `X * X.pinv = 1`. -/
theorem mul_pinv_eq_one_of_rank_eq {n m : ℕ} {X : Matrix (Fin n) (Fin m) ℝ}
    (hX : X.rank = n) : X * X.pinv = 1 := by
  have hcard : X.rank = Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using hX
  have hu : IsUnit (X * Xᴴ) := (Matrix.isUnit_self_mul_conjTranspose_iff_rank_eq_card X).mpr hcard
  have hinj : Function.Injective X.vecMul :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective X).mp hu
  have hdet : IsUnit (X * Xᴴ).det := (Matrix.isUnit_iff_isUnit_det _).mp hu
  rw [Matrix.pinv_eq_of_vecMul_injective hinj, ← Matrix.mul_assoc]
  exact Matrix.mul_nonsing_inv (X * Xᴴ) hdet

/-- If `x` is a discrete trajectory of `A` and `snapshotMatrixX x` has full row rank `n`, then
`dmdMatrix x = A`. -/
theorem dmdMatrix_eq_of_rank_eq {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin (m + 1) → Fin n → ℝ} (hx : IsDiscreteTrajectory A x)
    (hrank : (snapshotMatrixX x).rank = n) : dmdMatrix x = A := by
  rw [dmdMatrix_eq_mul_mul_pinv hx, mul_pinv_eq_one_of_rank_eq hrank, Matrix.mul_one]

private lemma range_prefixMatrix_eq_reachableSubmoduleUpTo {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {x : Fin (m + 1) → Fin n → ℝ}
    (hx : IsDiscreteTrajectory A x) {k : ℕ} (hk : k ≤ m + 1) :
    LinearMap.range
        (Matrix.of fun (i : Fin n) (j : Fin k) ↦ x ⟨j.1, lt_of_lt_of_le j.isLt hk⟩ i).mulVecLin =
      Matrix.reachableSubmoduleUpTo A (Matrix.replicateCol (Fin 1) (x 0)) k := by
  let M : Matrix (Fin n) (Fin k) ℝ :=
    Matrix.of fun (i : Fin n) (j : Fin k) ↦ x ⟨j.1, lt_of_lt_of_le j.isLt hk⟩ i
  let B : Matrix (Fin n) (Fin 1) ℝ := Matrix.replicateCol (Fin 1) (x 0)
  have hBx : ∀ c : Fin 1 → ℝ, B *ᵥ c = c 0 • x 0 := fun c ↦ by
    ext i
    simp [B, Matrix.mulVec, dotProduct, mul_comm]
  refine le_antisymm ?_ ?_
  · rintro _ ⟨u, rfl⟩
    have hcol (j : Fin k) :
        (A ^ (j : ℕ) * B) *ᵥ (fun _ : Fin 1 ↦ u j) =
          u j • x ⟨j.1, lt_of_lt_of_le j.isLt hk⟩ := by
      rw [← Matrix.mulVec_mulVec, hBx, Matrix.mulVec_smul, hx.eq_pow_mulVec ⟨j.1, _⟩]
    have hsum : M *ᵥ u = ∑ j : Fin k, (A ^ (j : ℕ) * B) *ᵥ fun _ : Fin 1 ↦ u j := by
      ext i
      simp only [Finset.sum_apply, hcol, Pi.smul_apply, smul_eq_mul, M, Matrix.mulVec,
        dotProduct, Matrix.of_apply]
      refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [Matrix.mulVecLin_apply, hsum]
    exact Submodule.sum_mem _ fun j _ ↦
      Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo j.isLt (fun _ ↦ u j)
  · rw [Matrix.reachableSubmoduleUpTo_def]
    refine iSup₂_le fun t ht ↦ ?_
    have htk : t < k := Finset.mem_range.mp ht
    rintro _ ⟨v, rfl⟩
    refine ⟨Pi.single ⟨t, htk⟩ (v 0), ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, hBx,
      Matrix.mulVec_smul]
    ext i
    have hpow := congrFun (hx.eq_pow_mulVec ⟨t, lt_of_lt_of_le htk hk⟩) i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.single_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.smul_apply, smul_eq_mul]
    change x ⟨t, lt_of_lt_of_le htk hk⟩ i * v 0 = v 0 * (A ^ t *ᵥ x 0) i
    rw [hpow, mul_comm]

private lemma range_snapshotMatrixX_eq_reachableSubmoduleUpTo {n m : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} {x : Fin (m + 1) → Fin n → ℝ}
    (hx : IsDiscreteTrajectory A x) :
    LinearMap.range (snapshotMatrixX x).mulVecLin =
      Matrix.reachableSubmoduleUpTo A (Matrix.replicateCol (Fin 1) (x 0)) m := by
  have hmat : snapshotMatrixX x =
      Matrix.of fun (i : Fin n) (j : Fin m) ↦ x ⟨j.1, Nat.lt_succ_of_lt j.isLt⟩ i := by
    ext i j
    rw [snapshotMatrixX_apply, Matrix.of_apply]
    rfl
  rw [hmat]
  exact range_prefixMatrix_eq_reachableSubmoduleUpTo hx (Nat.le_succ m)

private lemma range_controllabilityVectorMatrix_eq_reachableSubmodule {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ) :
    LinearMap.range (Matrix.controllabilityVectorMatrix A x₀).mulVecLin =
      Matrix.reachableSubmodule A (Matrix.replicateCol (Fin 1) x₀) := by
  rw [← Matrix.controllabilitySubspace_replicateCol_eq_range_controllabilityVectorMatrix,
    Matrix.controllabilitySubspace_eq_reachableSubmodule]

/-- For a discrete trajectory `x` of `A`, `snapshotMatrixX x` has full row rank `n` if and only if
`(A, x 0)` is controllable and `n ≤ m`. -/
theorem rank_snapshotMatrixX_eq_iff_controllable {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin (m + 1) → Fin n → ℝ} (hx : IsDiscreteTrajectory A x) :
    (snapshotMatrixX x).rank = n ↔
      Module.finrank ℝ (LinearMap.range (Matrix.controllabilityVectorMatrix A (x 0)).mulVecLin) =
          n ∧
        n ≤ m := by
  let B : Matrix (Fin n) (Fin 1) ℝ := Matrix.replicateCol (Fin 1) (x 0)
  have hle_ctrl :
      LinearMap.range (snapshotMatrixX x).mulVecLin ≤
        LinearMap.range (Matrix.controllabilityVectorMatrix A (x 0)).mulVecLin := by
    rw [range_snapshotMatrixX_eq_reachableSubmoduleUpTo hx,
      range_controllabilityVectorMatrix_eq_reachableSubmodule]
    exact Matrix.reachableSubmoduleUpTo_le_reachableSubmodule A B m
  have hctrl_le_n :
      Module.finrank ℝ (LinearMap.range (Matrix.controllabilityVectorMatrix A (x 0)).mulVecLin) ≤
        n := by
    simpa only [Matrix.rank, Fintype.card_fin] using
      (Matrix.controllabilityVectorMatrix A (x 0)).rank_le_height
  constructor
  · intro hrank
    have hm : n ≤ m := by
      have hw : (snapshotMatrixX x).rank ≤ m := by
        simpa only [Fintype.card_fin] using (snapshotMatrixX x).rank_le_width
      omega
    have hfin_le :
        (snapshotMatrixX x).rank ≤
          Module.finrank ℝ
            (LinearMap.range (Matrix.controllabilityVectorMatrix A (x 0)).mulVecLin) := by
      rw [Matrix.rank]
      exact Submodule.finrank_mono hle_ctrl
    exact ⟨by omega, hm⟩
  · rintro ⟨hctrl, hm⟩
    have hcard : Fintype.card (Fin n) ≤ m := by simpa only [Fintype.card_fin] using hm
    have heq :
        LinearMap.range (snapshotMatrixX x).mulVecLin =
          LinearMap.range (Matrix.controllabilityVectorMatrix A (x 0)).mulVecLin := by
      rw [range_snapshotMatrixX_eq_reachableSubmoduleUpTo hx,
        range_controllabilityVectorMatrix_eq_reachableSubmodule]
      exact Matrix.reachableSubmoduleUpTo_eq_of_card_le hcard
    rw [Matrix.rank, heq]
    exact hctrl

end FullRankAndControllability

/-! ### 3. Exact DMD on Invariant Subspaces -/

section ExactDMD

/-- On the column space `LinearMap.range (snapshotMatrixX x).mulVecLin`, `dmdMatrix x` agrees
exactly with the true discrete-time system matrix `A`. -/
theorem mulVec_dmdMatrix_eq_of_mem_range {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin (m + 1) → Fin n → ℝ} (hx : IsDiscreteTrajectory A x) {v : Fin n → ℝ}
    (hv : v ∈ LinearMap.range (snapshotMatrixX x).mulVecLin) :
    dmdMatrix x *ᵥ v = A *ᵥ v := by
  rcases hv with ⟨u, rfl⟩
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, dmdMatrix_eq_mul_mul_pinv hx,
    Matrix.mul_assoc A, (snapshotMatrixX x).mul_pinv_mul_self, Matrix.mulVec_mulVec]

/-- For a discrete trajectory `x` of `A` and a trimmed SVD `D` of `snapshotMatrixX x`,
`LinearMap.range D.U.mulVecLin` is `dmdMatrix x`-invariant if and only if it is `A`-invariant. -/
theorem dmd_invariant_iff_matrix_invariant {n m r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin (m + 1) → Fin n → ℝ} {D : Matrix.CompactSVD n m r}
    (hx : IsDiscreteTrajectory A x) (hsvd : IsTrimmedSVD D (snapshotMatrixX x)) :
    (∀ v ∈ LinearMap.range D.U.mulVecLin, dmdMatrix x *ᵥ v ∈ LinearMap.range D.U.mulVecLin) ↔
      (∀ v ∈ LinearMap.range D.U.mulVecLin, A *ᵥ v ∈ LinearMap.range D.U.mulVecLin) := by
  refine ⟨fun h v hv ↦ ?_, fun h v hv ↦ ?_⟩
  · rw [← mulVec_dmdMatrix_eq_of_mem_range hx (hsvd.range_mulVecLin_eq.symm ▸ hv)]
    exact h v hv
  · rw [mulVec_dmdMatrix_eq_of_mem_range hx (hsvd.range_mulVecLin_eq.symm ▸ hv)]
    exact h v hv

/-- The column space of `snapshotMatrixX x` equals the span of the first `m` snapshots
`x 0, …, x (m - 1)`. -/
theorem range_snapshotMatrixX_eq_span {n m : ℕ} (x : Fin (m + 1) → Fin n → ℝ) :
    LinearMap.range (snapshotMatrixX x).mulVecLin =
      Submodule.span ℝ (Set.range fun j : Fin m ↦ x j.castSucc) := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨u, rfl⟩
    have hsum : snapshotMatrixX x *ᵥ u = ∑ j : Fin m, u j • x j.castSucc := by
      ext i
      simp [Matrix.mulVec, dotProduct, snapshotMatrixX_apply, Finset.sum_apply, mul_comm]
    rw [Matrix.mulVecLin_apply, hsum]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ (u j) (Submodule.subset_span ⟨j, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine ⟨Pi.single j 1, ?_⟩
    ext i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, snapshotMatrixX_apply]

/-- For a discrete trajectory `x` of `A` and `n ≤ m`, the column space of `snapshotMatrixX x`
equals the span of all `m + 1` snapshots. -/
theorem range_snapshotMatrixX_eq_span_of_le {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin (m + 1) → Fin n → ℝ} (hx : IsDiscreteTrajectory A x) (hm : n ≤ m) :
    LinearMap.range (snapshotMatrixX x).mulVecLin = Submodule.span ℝ (Set.range x) := by
  let B : Matrix (Fin n) (Fin 1) ℝ := Matrix.replicateCol (Fin 1) (x 0)
  have hspan_x : Submodule.span ℝ (Set.range x) = Matrix.reachableSubmoduleUpTo A B (m + 1) := by
    have hM :
        LinearMap.range
            (Matrix.of fun (i : Fin n) (j : Fin (m + 1)) ↦ x ⟨j.1, j.isLt⟩ i).mulVecLin =
          Submodule.span ℝ (Set.range x) := by
      refine le_antisymm ?_ ?_
      · rintro _ ⟨u, rfl⟩
        have hsum :
            Matrix.of (fun (i : Fin n) (j : Fin (m + 1)) ↦ x ⟨j.1, j.isLt⟩ i) *ᵥ u =
              ∑ j : Fin (m + 1), u j • x j := by
          ext i
          simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
        rw [Matrix.mulVecLin_apply, hsum]
        exact Submodule.sum_mem _ fun j _ ↦
          Submodule.smul_mem _ (u j) (Submodule.subset_span ⟨j, rfl⟩)
      · rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        refine ⟨Pi.single j 1, ?_⟩
        ext i
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [← hM]
    exact range_prefixMatrix_eq_reachableSubmoduleUpTo hx (le_refl (m + 1))
  have hcard : Fintype.card (Fin n) ≤ m := by simpa only [Fintype.card_fin] using hm
  rw [range_snapshotMatrixX_eq_reachableSubmoduleUpTo hx, hspan_x,
    Matrix.reachableSubmoduleUpTo_eq_of_card_le hcard,
    Matrix.reachableSubmoduleUpTo_eq_of_card_le (Nat.le_succ_of_le hcard)]

/-- If `x` is a discrete trajectory of `A` and the rank stabilizes at prefix index `k : Fin m`,
then `LinearMap.range (snapshotMatrixX x).mulVecLin` is `A`-invariant and `dmdMatrix x`-invariant.
-/
theorem range_snapshotMatrixX_invariant_of_rank_eq {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin (m + 1) → Fin n → ℝ} (hx : IsDiscreteTrajectory A x) (k : Fin m)
    (hrank :
      (Matrix.of fun (i : Fin n) (j : Fin (k.1 + 1)) ↦ x ⟨j.1, by omega⟩ i).rank =
        (Matrix.of fun (i : Fin n) (j : Fin (k.1 + 2)) ↦ x ⟨j.1, by omega⟩ i).rank) :
    (∀ v ∈ LinearMap.range (snapshotMatrixX x).mulVecLin,
        A *ᵥ v ∈ LinearMap.range (snapshotMatrixX x).mulVecLin) ∧
      (∀ v ∈ LinearMap.range (snapshotMatrixX x).mulVecLin,
        dmdMatrix x *ᵥ v ∈ LinearMap.range (snapshotMatrixX x).mulVecLin) := by
  let B : Matrix (Fin n) (Fin 1) ℝ := Matrix.replicateCol (Fin 1) (x 0)
  let S₁ : Submodule ℝ (Fin n → ℝ) := Matrix.reachableSubmoduleUpTo A B (k.1 + 1)
  let S₂ : Submodule ℝ (Fin n → ℝ) := Matrix.reachableSubmoduleUpTo A B (k.1 + 2)
  have hS₁₂ : S₁ = S₂ := by
    refine Submodule.eq_of_le_of_finrank_eq
      (Matrix.reachableSubmoduleUpTo_mono A B (Nat.le_succ _)) ?_
    have hr₁ := congrArg (fun S : Submodule ℝ (Fin n → ℝ) ↦ Module.finrank ℝ S)
      (range_prefixMatrix_eq_reachableSubmoduleUpTo hx (by omega : k.1 + 1 ≤ m + 1))
    have hr₂ := congrArg (fun S : Submodule ℝ (Fin n → ℝ) ↦ Module.finrank ℝ S)
      (range_prefixMatrix_eq_reachableSubmoduleUpTo hx (by omega : k.1 + 2 ≤ m + 1))
    simpa only [Matrix.rank, S₁, S₂] using hr₁.symm.trans (hrank.trans hr₂)
  have hS₁_inv : ∀ v ∈ S₁, A *ᵥ v ∈ S₁ := by
    intro v hv
    have hle : Submodule.map A.mulVecLin S₁ ≤ S₁ := by
      rw [Submodule.map_le_iff_le_comap,
        show S₁ = Matrix.reachableSubmoduleUpTo A B (k.1 + 1) from rfl,
        Matrix.reachableSubmoduleUpTo_def]
      refine iSup₂_le fun t ht ↦ ?_
      have htk : t < k.1 + 1 := Finset.mem_range.mp ht
      rintro _ ⟨u, rfl⟩
      change A *ᵥ ((A ^ t * B) *ᵥ u) ∈ S₁
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← pow_succ', hS₁₂]
      exact Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo (by omega) u
    exact hle ⟨v, hv, rfl⟩
  have hpow_mem : ∀ t : ℕ, ∀ u : Fin 1 → ℝ, (A ^ t * B) *ᵥ u ∈ S₁ := fun t ↦ by
    induction t with
    | zero =>
      intro u
      exact Matrix.pow_mul_mulVec_mem_reachableSubmoduleUpTo (Nat.succ_pos k.1) u
    | succ t ih =>
      intro u
      rw [pow_succ', Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
      exact hS₁_inv _ (ih u)
  have hrange_eq : LinearMap.range (snapshotMatrixX x).mulVecLin = S₁ := by
    rw [range_snapshotMatrixX_eq_reachableSubmoduleUpTo hx]
    refine le_antisymm ?_ (Matrix.reachableSubmoduleUpTo_mono A B (by omega))
    rw [Matrix.reachableSubmoduleUpTo_def]
    refine iSup₂_le fun t _ ↦ ?_
    rintro _ ⟨u, rfl⟩
    exact hpow_mem t u
  rw [hrange_eq]
  refine ⟨hS₁_inv, fun v hv ↦ ?_⟩
  rw [mulVec_dmdMatrix_eq_of_mem_range hx (hrange_eq.symm ▸ hv)]
  exact hS₁_inv v hv

/-- If `x` is a discrete trajectory of `A` and the span of the first `m` snapshots equals the span
of all `m + 1` snapshots, then `LinearMap.range (snapshotMatrixX x).mulVecLin` is `A`-invariant. -/
theorem range_snapshotMatrixX_invariant_of_span_eq {n m : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin (m + 1) → Fin n → ℝ} (hx : IsDiscreteTrajectory A x)
    (hspan :
      Submodule.span ℝ (Set.range fun j : Fin m ↦ x j.castSucc) = Submodule.span ℝ (Set.range x)) :
    ∀ v ∈ LinearMap.range (snapshotMatrixX x).mulVecLin,
      A *ᵥ v ∈ LinearMap.range (snapshotMatrixX x).mulVecLin := by
  rw [range_snapshotMatrixX_eq_span]
  have hmap :
      Submodule.map A.mulVecLin (Submodule.span ℝ (Set.range fun j : Fin m ↦ x j.castSucc)) ≤
        Submodule.span ℝ (Set.range fun j : Fin m ↦ x j.castSucc) := by
    rw [Submodule.map_span_le]
    rintro _ ⟨j, rfl⟩
    change A *ᵥ x j.castSucc ∈ _
    rw [← hx j, hspan]
    exact Submodule.subset_span ⟨j.succ, rfl⟩
  exact fun v hv ↦ hmap ⟨v, hv, rfl⟩

/-- Forward exact DMD theorem: if `LinearMap.range D.U.mulVecLin` is `dmdMatrix x`-invariant for a
trimmed SVD `D` of `snapshotMatrixX x` on a discrete trajectory `x` of `A`, then
`(A ^ i - dmdMatrix x ^ i) *ᵥ v = 0` for all `i : ℕ` and all `v ∈ LinearMap.range D.U.mulVecLin`.
-/
theorem exactDMD_of_mem_range {n m r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin (m + 1) → Fin n → ℝ} {D : Matrix.CompactSVD n m r}
    (hx : IsDiscreteTrajectory A x) (hsvd : IsTrimmedSVD D (snapshotMatrixX x))
    (hinv : ∀ w ∈ LinearMap.range D.U.mulVecLin, dmdMatrix x *ᵥ w ∈ LinearMap.range D.U.mulVecLin) :
    ∀ i : ℕ, ∀ v ∈ LinearMap.range D.U.mulVecLin, (A ^ i - dmdMatrix x ^ i) *ᵥ v = 0 := by
  have haux :
      ∀ i : ℕ, ∀ v ∈ LinearMap.range D.U.mulVecLin,
        dmdMatrix x ^ i *ᵥ v = A ^ i *ᵥ v ∧ dmdMatrix x ^ i *ᵥ v ∈ LinearMap.range D.U.mulVecLin :=
    fun i v hv ↦ by
      induction i with
      | zero => refine ⟨by simp [Matrix.one_mulVec], by simpa [Matrix.one_mulVec] using hv⟩
      | succ i ih =>
        rcases ih with ⟨ih_eq, ih_mem⟩
        have hstep : dmdMatrix x *ᵥ (dmdMatrix x ^ i *ᵥ v) = A *ᵥ (dmdMatrix x ^ i *ᵥ v) :=
          mulVec_dmdMatrix_eq_of_mem_range hx (hsvd.range_mulVecLin_eq.symm ▸ ih_mem)
        refine ⟨?_, ?_⟩
        · rw [pow_succ', ← Matrix.mulVec_mulVec, hstep, ih_eq, Matrix.mulVec_mulVec, ← pow_succ']
        · rw [pow_succ', ← Matrix.mulVec_mulVec]
          exact hinv _ ih_mem
  intro i v hv
  rw [Matrix.sub_mulVec, sub_eq_zero]
  exact (haux i v hv).1.symm

/-- Orthogonal projection decomposition `v = (D.U * D.Uᵀ) *ᵥ v + (v - (D.U * D.Uᵀ) *ᵥ v)`
associated with a trimmed SVD `D` of `X`. -/
theorem orthogonal_decomp_of_isTrimmedSVD {n m r : ℕ} {X : Matrix (Fin n) (Fin m) ℝ}
    {D : Matrix.CompactSVD n m r} (hsvd : IsTrimmedSVD D X) (v : Fin n → ℝ) :
    let vU : Fin n → ℝ := (D.U * D.Uᵀ) *ᵥ v
    let vPerp : Fin n → ℝ := v - vU
    v = vU + vPerp ∧
      vU ∈ LinearMap.range D.U.mulVecLin ∧
      ∀ u ∈ LinearMap.range D.U.mulVecLin, dotProduct u vPerp = 0 := by
  intro vU vPerp
  refine ⟨(add_sub_cancel vU v).symm, ⟨D.Uᵀ *ᵥ v, by simp [vU, Matrix.mulVec_mulVec]⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  rw [Matrix.mulVecLin_apply, dotProduct_mulVec_eq_dotProduct_transpose]
  have hUorth : D.Uᵀ * D.U = 1 := Matrix.isOrthonormalCols_iff.mp hsvd.1.1
  have hperp : D.Uᵀ *ᵥ vPerp = 0 := by
    simp only [vPerp, vU, Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← Matrix.mul_assoc D.Uᵀ D.U D.Uᵀ,
      hUorth, Matrix.one_mul, sub_self]
  rw [hperp, dotProduct_zero]

/-- Single-step exact DMD characterization: under `ker(A) ∩ (range D.U)⊥ = {0}`, a vector `v`
satisfies `(A - dmdMatrix x) *ᵥ v = 0` if and only if `v ∈ LinearMap.range D.U.mulVecLin`. -/
theorem exactDMD_one_iff_mem_range {n m r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin (m + 1) → Fin n → ℝ} {D : Matrix.CompactSVD n m r}
    (hx : IsDiscreteTrajectory A x) (hsvd : IsTrimmedSVD D (snapshotMatrixX x))
    (hker : ∀ w : Fin n → ℝ, A *ᵥ w = 0 →
      (∀ u ∈ LinearMap.range D.U.mulVecLin, dotProduct u w = 0) → w = 0)
    (v : Fin n → ℝ) :
    (A - dmdMatrix x) *ᵥ v = 0 ↔ v ∈ LinearMap.range D.U.mulVecLin := by
  constructor
  · intro hv
    obtain ⟨hsplit, hvU_mem, hvPerp_orth⟩ := orthogonal_decomp_of_isTrimmedSVD hsvd v
    set vU : Fin n → ℝ := (D.U * D.Uᵀ) *ᵥ v
    set vPerp : Fin n → ℝ := v - vU
    have hdmd : dmdMatrix x *ᵥ v = A *ᵥ vU := by
      rw [dmdMatrix_eq_mul_mul_transpose_of_isTrimmedSVD hx hsvd, Matrix.mul_assoc,
        ← Matrix.mulVec_mulVec]
    have hAper : A *ᵥ vPerp = 0 := by
      rw [Matrix.sub_mulVec, sub_eq_zero, hdmd] at hv
      simp only [vPerp, Matrix.mulVec_sub, hv, sub_self]
    have hvPerp_zero : vPerp = 0 := hker vPerp hAper hvPerp_orth
    have hveq : v = vU := by
      rw [hsplit, hvPerp_zero, add_zero]
    exact hveq ▸ hvU_mem
  · intro hv
    rw [Matrix.sub_mulVec, sub_eq_zero,
      mulVec_dmdMatrix_eq_of_mem_range hx (hsvd.range_mulVecLin_eq.symm ▸ hv)]

/-- Full exact DMD iff theorem: if `LinearMap.range D.U.mulVecLin` is `dmdMatrix x`-invariant and
`ker(A) ∩ (range D.U)⊥ = {0}`, then `(∀ i : ℕ, (A ^ i - dmdMatrix x ^ i) *ᵥ v = 0)` if and only if
`v ∈ LinearMap.range D.U.mulVecLin`. -/
theorem exactDMD_iff_mem_range {n m r : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {x : Fin (m + 1) → Fin n → ℝ} {D : Matrix.CompactSVD n m r}
    (hx : IsDiscreteTrajectory A x) (hsvd : IsTrimmedSVD D (snapshotMatrixX x))
    (hinv : ∀ w ∈ LinearMap.range D.U.mulVecLin, dmdMatrix x *ᵥ w ∈ LinearMap.range D.U.mulVecLin)
    (hker : ∀ w : Fin n → ℝ, A *ᵥ w = 0 →
      (∀ u ∈ LinearMap.range D.U.mulVecLin, dotProduct u w = 0) → w = 0)
    (v : Fin n → ℝ) :
    (∀ i : ℕ, (A ^ i - dmdMatrix x ^ i) *ᵥ v = 0) ↔ v ∈ LinearMap.range D.U.mulVecLin := by
  refine ⟨fun h ↦ ?_, fun hv i ↦ exactDMD_of_mem_range hx hsvd hinv i v hv⟩
  have h1 := h 1
  simp only [pow_one] at h1
  exact (exactDMD_one_iff_mem_range hx hsvd hker v).mp h1

end ExactDMD

end Papers.arxiv_2109_06765
