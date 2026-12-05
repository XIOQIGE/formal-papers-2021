module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suprosanna Shit, Ivan Ezhov, Leon Mächler,
   Abinav R., Jana Lipkova, Johannes C. Paetzold, Florian Kofler, Marie Piraud, and Bjoern H.
   Menze, "Semi-Implicit Neural Solver for Time-dependent Partial Differential Equations",
   arXiv:2109.01467 (v1), https://arxiv.org/abs/2109.01467. Original paper copyright (c) 2021
   Shit and Ezhov et al. (the authors), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md.
-/

public import Papers.arxiv_2109_01467.Convergence
public import Papers.arxiv_2109_01467.Generalization

/-!
# 1D Central Stencils and 2D Advection-Diffusion Kronecker Discretization

One-dimensional central first- and second-difference Toeplitz stencils on `Fin M` and the
four-operator Kronecker central-difference discretization of the 2D linear advection-diffusion
equation on `Fin M × Fin M` with Dirichlet boundary projection and intended-domain joint
non-vacuity on the $64 \times 64$ experimental mesh.

## Main declarations

* **1D central finite-difference stencils on `Fin M`**:
  `Papers.arxiv_2109_01467.centralFirstDiff1D`,
  `Papers.arxiv_2109_01467.isToeplitzMatrix_centralFirstDiff1D`,
  `Papers.arxiv_2109_01467.diag_centralFirstDiff1D_eq_zero`,
  `Papers.arxiv_2109_01467.l2_opNorm_centralFirstDiff1D_le_one`,
  `Papers.arxiv_2109_01467.centralSecondDiff1D`,
  `Papers.arxiv_2109_01467.isToeplitzMatrix_centralSecondDiff1D`,
  `Papers.arxiv_2109_01467.isSymm_centralSecondDiff1D`,
  `Papers.arxiv_2109_01467.diag_offDiagStencil_centralSecondDiff1D`,
  `Papers.arxiv_2109_01467.l2_opNorm_offDiagStencil_centralSecondDiff1D_le_two`.
* **2D advection-diffusion Kronecker discretization and $64 \times 64$ witness**:
  `Papers.arxiv_2109_01467.advDiff2DOps`, `Papers.arxiv_2109_01467.advDiff2DCenters`,
  `Papers.arxiv_2109_01467.advDiff2DOrders`, `Papers.arxiv_2109_01467.advDiff2DCoeffs`,
  `Papers.arxiv_2109_01467.interiorMaskVec2D`, `Papers.arxiv_2109_01467.interiorMask2D`,
  `Papers.arxiv_2109_01467.isBinaryMask_interiorMask2D`,
  `Papers.arxiv_2109_01467.l2_opNorm_interiorMask2D`,
  `Papers.arxiv_2109_01467.diag_offDiagStencil_advDiff2DOps`,
  `Papers.arxiv_2109_01467.sum_offDiagStencil_norm_advDiff2DOps_le_six`,
  `Papers.arxiv_2109_01467.advectionDiffusion2D_joint_nonvacuity`,
  `Papers.arxiv_2109_01467.advectionDiffusion2D_mesh64_witness`.

## Source correspondence

Formalizes Section 3.1 (`03_experiments.tex:14-39`, `\label{exp:2d}`, `\label{eq:exp1}`, Eq. 17)
of `arXiv:2109.01467v1`.
-/

@[expose] public section

open scoped BigOperators Matrix Topology Matrix.Norms.L2Operator Kronecker

namespace Papers.arxiv_2109_01467

/-! ### 3. 1D central finite-difference stencils on `Fin M` -/

section CentralDiff1D

private def shiftRight1D (M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j : Fin M ↦ if (i : ℕ) + 1 = (j : ℕ) then 1 else 0

private lemma conjTranspose_mul_self_shiftRight1D (M : ℕ) :
    (shiftRight1D M)ᴴ * shiftRight1D M =
      Matrix.diagonal fun j : Fin M ↦ if 0 < (j : ℕ) then (1 : ℝ) else 0 := by
  ext j k
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_trivial, shiftRight1D,
    Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    by_cases hj : 0 < (j : ℕ)
    · simp only [hj, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨(j : ℕ) - 1, by omega⟩]
      · simp [show (j : ℕ) - 1 + 1 = (j : ℕ) by omega]
      · intro i _ hi
        have hne : (i : ℕ) + 1 ≠ (j : ℕ) := fun heq ↦ hi (Fin.ext (by
          change (i : ℕ) = (j : ℕ) - 1; omega))
        simp [hne]
      · simp
    · simp only [hj, ↓reduceIte]
      exact Finset.sum_eq_zero fun i _ ↦ by
        have hne : (i : ℕ) + 1 ≠ (j : ℕ) := by omega
        simp [hne]
  · simp only [hjk, ↓reduceIte]
    exact Finset.sum_eq_zero fun i _ ↦ by
      by_cases hij : (i : ℕ) + 1 = (j : ℕ)
      · simp [hij, Fin.val_ne_of_ne hjk]
      · simp [hij]

private lemma l2_opNorm_shiftRight1D_le_one (M : ℕ) : ‖shiftRight1D M‖ ≤ 1 := by
  have hmask : IsBinaryMask ((shiftRight1D M)ᴴ * shiftRight1D M) := by
    rw [conjTranspose_mul_self_shiftRight1D, isBinaryMask_iff]
    refine ⟨fun j ↦ if 0 < (j : ℕ) then 1 else 0, isBinaryMaskVec_iff.mpr fun j ↦ ?_, rfl⟩
    by_cases hj : 0 < (j : ℕ) <;> simp [hj]
  have hsq : ‖shiftRight1D M‖ * ‖shiftRight1D M‖ ≤ 1 * 1 := by
    simpa only [Matrix.l2_opNorm_conjTranspose_mul_self, mul_one] using hmask.l2_opNorm_le_one
  nlinarith [norm_nonneg (shiftRight1D M)]

/-- 1D `M × M` central first-difference matrix `(u_{i+1} - u_{i-1}) / 2` with zero Dirichlet
truncation at endpoints. -/
noncomputable def centralFirstDiff1D (M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j : Fin M ↦
    if (i : ℕ) + 1 = (j : ℕ) then 1 / 2 else if (j : ℕ) + 1 = (i : ℕ) then -(1 / 2) else 0
theorem centralFirstDiff1D_def (M : ℕ) : centralFirstDiff1D M = Matrix.of fun i j : Fin M ↦
    if (i : ℕ) + 1 = (j : ℕ) then 1 / 2 else if (j : ℕ) + 1 = (i : ℕ) then -(1 / 2) else 0 := rfl
@[simp, grind =] theorem centralFirstDiff1D_apply (M : ℕ) (i j : Fin M) :
    centralFirstDiff1D M i j =
      if (i : ℕ) + 1 = (j : ℕ) then 1 / 2 else if (j : ℕ) + 1 = (i : ℕ) then -(1 / 2) else 0 := rfl

/-- `centralFirstDiff1D M` is a Toeplitz matrix with symbol `τ(1) = 1/2`, `τ(-1) = -1/2`, and `0`
elsewhere. -/
theorem isToeplitzMatrix_centralFirstDiff1D (M : ℕ) :
    IsToeplitzMatrix (centralFirstDiff1D M) := by
  rw [isToeplitzMatrix_def]
  refine ⟨fun k ↦ if k = 1 then 1 / 2 else if k = -1 then -(1 / 2) else 0, fun i j ↦ ?_⟩
  have h1 : ((j : ℤ) - (i : ℤ) = 1) ↔ (i : ℕ) + 1 = (j : ℕ) := by omega
  have h2 : ((j : ℤ) - (i : ℤ) = -1) ↔ (j : ℕ) + 1 = (i : ℕ) := by omega
  rw [centralFirstDiff1D_apply]
  by_cases hij : (i : ℕ) + 1 = (j : ℕ)
  · simp [hij, h1.mpr hij]
  · have h1' : (j : ℤ) - (i : ℤ) ≠ 1 := fun h ↦ hij (h1.mp h)
    by_cases hji : (j : ℕ) + 1 = (i : ℕ)
    · simp [hij, hji, h2.mpr hji]
    · simp [hij, hji, h1', show (j : ℤ) - (i : ℤ) ≠ -1 from fun h ↦ hji (h2.mp h)]

/-- `centralFirstDiff1D M` has zero main diagonal. -/
theorem diag_centralFirstDiff1D_eq_zero (M : ℕ) : Matrix.diag (centralFirstDiff1D M) = 0 := by
  ext i; simp [Matrix.diag_apply]

/-- The 1D central first-difference stencil `centralFirstDiff1D M` has Euclidean `L²` operator norm
at most `1` for every `M : ℕ`. -/
theorem l2_opNorm_centralFirstDiff1D_le_one (M : ℕ) : ‖centralFirstDiff1D M‖ ≤ 1 := by
  have hdecomp : centralFirstDiff1D M =
      (1 / 2 : ℝ) • shiftRight1D M - (1 / 2 : ℝ) • (shiftRight1D M)ᴴ := by
    ext i j
    simp only [centralFirstDiff1D_apply, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.conjTranspose_apply, star_trivial, shiftRight1D, Matrix.of_apply, smul_eq_mul]
    by_cases hij : (i : ℕ) + 1 = (j : ℕ)
    · simp [hij, show (j : ℕ) + 1 ≠ (i : ℕ) by omega]
    · by_cases hji : (j : ℕ) + 1 = (i : ℕ) <;> simp [hij, hji]
  rw [hdecomp]
  calc
    ‖(1 / 2 : ℝ) • shiftRight1D M - (1 / 2 : ℝ) • (shiftRight1D M)ᴴ‖
        ≤ ‖(1 / 2 : ℝ) • shiftRight1D M‖ + ‖(1 / 2 : ℝ) • (shiftRight1D M)ᴴ‖ := norm_sub_le _ _
    _ = (1 / 2) * ‖shiftRight1D M‖ + (1 / 2) * ‖shiftRight1D M‖ := by
          rw [norm_smul, norm_smul, Matrix.l2_opNorm_conjTranspose]; norm_num
    _ ≤ (1 / 2) * 1 + (1 / 2) * 1 := by gcongr <;> exact l2_opNorm_shiftRight1D_le_one M
    _ = 1 := by norm_num

/-- 1D `M × M` second-order central-difference Laplacian matrix `u_{i+1} - 2 u_i + u_{i-1}` with
zero Dirichlet truncation at endpoints. -/
noncomputable def centralSecondDiff1D (M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j : Fin M ↦
    if i = j then -2 else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then 1 else 0
theorem centralSecondDiff1D_def (M : ℕ) : centralSecondDiff1D M = Matrix.of fun i j : Fin M ↦
    if i = j then -2 else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then 1 else 0 := rfl
@[simp, grind =] theorem centralSecondDiff1D_apply (M : ℕ) (i j : Fin M) :
    centralSecondDiff1D M i j =
      if i = j then -2 else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then 1 else 0 := rfl

/-- `centralSecondDiff1D M` is a Toeplitz matrix with symbol `τ(0) = -2`, `τ(±1) = 1`, and `0`
elsewhere. -/
theorem isToeplitzMatrix_centralSecondDiff1D (M : ℕ) :
    IsToeplitzMatrix (centralSecondDiff1D M) := by
  rw [isToeplitzMatrix_def]
  refine ⟨fun k ↦ if k = 0 then -2 else if k = 1 ∨ k = -1 then 1 else 0, fun i j ↦ ?_⟩
  have h0 : ((j : ℤ) - (i : ℤ) = 0) ↔ i = j := by
    rw [sub_eq_zero, Nat.cast_inj, Fin.ext_iff, eq_comm]
  have h1 : ((j : ℤ) - (i : ℤ) = 1 ∨ (j : ℤ) - (i : ℤ) = -1) ↔
      (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) := by omega
  rw [centralSecondDiff1D_apply]
  by_cases hij : i = j
  · simp [hij]
  · have h0' : (j : ℤ) - (i : ℤ) ≠ 0 := fun h ↦ hij (h0.mp h)
    by_cases hadj : (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)
    · simp [hij, hadj, h0', h1.mpr hadj]
    · simp [hij, hadj, h0',
        show ¬ ((j : ℤ) - (i : ℤ) = 1 ∨ (j : ℤ) - (i : ℤ) = -1) from fun h ↦ hadj (h1.mp h)]

/-- `centralSecondDiff1D M` is symmetric. -/
theorem isSymm_centralSecondDiff1D (M : ℕ) : (centralSecondDiff1D M).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply, centralSecondDiff1D_apply, centralSecondDiff1D_apply]
  by_cases hij : i = j <;> simp [hij, Ne.symm, or_comm]

/-- Subtracting central weight `-2` from `centralSecondDiff1D M` yields a zero-diagonal stencil. -/
theorem diag_offDiagStencil_centralSecondDiff1D (M : ℕ) :
    Matrix.diag (offDiagStencil (centralSecondDiff1D M) (-2)) = 0 :=
  diag_offDiagStencil_eq_zero fun i ↦ by simp

/-- The off-diagonal 1D central second-difference stencil
`offDiagStencil (centralSecondDiff1D M) (-2)` has Euclidean `L²` operator norm at most `2` for
every `M : ℕ`. -/
theorem l2_opNorm_offDiagStencil_centralSecondDiff1D_le_two (M : ℕ) :
    ‖offDiagStencil (centralSecondDiff1D M) (-2)‖ ≤ 2 := by
  have hdecomp : offDiagStencil (centralSecondDiff1D M) (-2) =
      shiftRight1D M + (shiftRight1D M)ᴴ := by
    ext i j
    simp only [offDiagStencil_apply, centralSecondDiff1D_apply, Matrix.add_apply,
      Matrix.conjTranspose_apply, star_trivial, shiftRight1D, Matrix.of_apply]
    by_cases hij : i = j
    · subst hij; simp
    · by_cases h1 : (i : ℕ) + 1 = (j : ℕ)
      · simp [hij, h1, show (j : ℕ) + 1 ≠ (i : ℕ) by omega]
      · by_cases h2 : (j : ℕ) + 1 = (i : ℕ) <;> simp [hij, h1, h2]
  rw [hdecomp]
  calc
    ‖shiftRight1D M + (shiftRight1D M)ᴴ‖ ≤ ‖shiftRight1D M‖ + ‖(shiftRight1D M)ᴴ‖ := norm_add_le _ _
    _ = ‖shiftRight1D M‖ + ‖shiftRight1D M‖ := by rw [Matrix.l2_opNorm_conjTranspose]
    _ ≤ 1 + 1 := add_le_add (l2_opNorm_shiftRight1D_le_one M) (l2_opNorm_shiftRight1D_le_one M)
    _ = 2 := one_add_one_eq_two

end CentralDiff1D

/-! ### 4. 2D advection-diffusion Kronecker discretization and $64 \times 64$ joint non-vacuity -/

section AdvectionDiffusion2D

/-- Four 2D spatial differential operators `(∂_x, ∂_y, ∂_xx, ∂_yy)` on `Fin M × Fin M`
constructed via Kronecker products of `centralFirstDiff1D M` and `centralSecondDiff1D M` with `1`.
-/
noncomputable def advDiff2DOps (M : ℕ) : Fin 4 → Matrix (Fin M × Fin M) (Fin M × Fin M) ℝ :=
  ![centralFirstDiff1D M ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ),
    (1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ centralFirstDiff1D M,
    centralSecondDiff1D M ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ),
    (1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ centralSecondDiff1D M]
theorem advDiff2DOps_def (M : ℕ) : advDiff2DOps M =
    ![centralFirstDiff1D M ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ),
      (1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ centralFirstDiff1D M,
      centralSecondDiff1D M ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ),
      (1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ centralSecondDiff1D M] := rfl
@[simp, grind =] theorem advDiff2DOps_zero (M : ℕ) :
    advDiff2DOps M 0 = centralFirstDiff1D M ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ) := rfl
@[simp, grind =] theorem advDiff2DOps_one (M : ℕ) :
    advDiff2DOps M 1 = (1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ centralFirstDiff1D M := rfl
@[simp, grind =] theorem advDiff2DOps_two (M : ℕ) :
    advDiff2DOps M 2 = centralSecondDiff1D M ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ) := rfl
@[simp, grind =] theorem advDiff2DOps_three (M : ℕ) :
    advDiff2DOps M 3 = (1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ centralSecondDiff1D M := rfl

/-- Central diagonal weights `![0, 0, -2, -2]` of the 2D central advection-diffusion stencils. -/
def advDiff2DCenters : Fin 4 → ℝ := ![0, 0, -2, -2]
theorem advDiff2DCenters_def : advDiff2DCenters = ![0, 0, -2, -2] := rfl
@[simp, grind =] theorem advDiff2DCenters_zero : advDiff2DCenters 0 = 0 := rfl
@[simp, grind =] theorem advDiff2DCenters_one : advDiff2DCenters 1 = 0 := rfl
@[simp, grind =] theorem advDiff2DCenters_two : advDiff2DCenters 2 = -2 := rfl
@[simp, grind =] theorem advDiff2DCenters_three : advDiff2DCenters 3 = -2 := rfl

/-- Derivative orders `![1, 1, 2, 2]` of the 2D advection-diffusion operators. -/
def advDiff2DOrders : Fin 4 → ℕ := ![1, 1, 2, 2]
theorem advDiff2DOrders_def : advDiff2DOrders = ![1, 1, 2, 2] := rfl
@[simp, grind =] theorem advDiff2DOrders_zero : advDiff2DOrders 0 = 1 := rfl
@[simp, grind =] theorem advDiff2DOrders_one : advDiff2DOrders 1 = 1 := rfl
@[simp, grind =] theorem advDiff2DOrders_two : advDiff2DOrders 2 = 2 := rfl
@[simp, grind =] theorem advDiff2DOrders_three : advDiff2DOrders 3 = 2 := rfl

/-- Constant coefficient fields `![fun _ ↦ vx, fun _ ↦ vy, fun _ ↦ κxx, fun _ ↦ κyy]` on
`Fin M × Fin M`. -/
def advDiff2DCoeffs (M : ℕ) (vx vy κxx κyy : ℝ) : Fin 4 → (Fin M × Fin M) → ℝ :=
  ![fun _ ↦ vx, fun _ ↦ vy, fun _ ↦ κxx, fun _ ↦ κyy]
theorem advDiff2DCoeffs_def (M : ℕ) (vx vy κxx κyy : ℝ) :
    advDiff2DCoeffs M vx vy κxx κyy = ![fun _ ↦ vx, fun _ ↦ vy, fun _ ↦ κxx, fun _ ↦ κyy] := rfl
@[simp, grind =] theorem advDiff2DCoeffs_zero (M : ℕ) (vx vy κxx κyy : ℝ) :
    advDiff2DCoeffs M vx vy κxx κyy 0 = fun _ ↦ vx := rfl
@[simp, grind =] theorem advDiff2DCoeffs_one (M : ℕ) (vx vy κxx κyy : ℝ) :
    advDiff2DCoeffs M vx vy κxx κyy 1 = fun _ ↦ vy := rfl
@[simp, grind =] theorem advDiff2DCoeffs_two (M : ℕ) (vx vy κxx κyy : ℝ) :
    advDiff2DCoeffs M vx vy κxx κyy 2 = fun _ ↦ κxx := rfl
@[simp, grind =] theorem advDiff2DCoeffs_three (M : ℕ) (vx vy κxx κyy : ℝ) :
    advDiff2DCoeffs M vx vy κxx κyy 3 = fun _ ↦ κyy := rfl

/-- Binary interior indicator vector on `Fin M × Fin M` taking value `1` on strict interior nodes
`0 < p.1 < M - 1` and `0 < p.2 < M - 1`, and `0` on the boundary frame. -/
def interiorMaskVec2D (M : ℕ) (p : Fin M × Fin M) : ℝ :=
  if (0 < (p.1 : ℕ) ∧ (p.1 : ℕ) + 1 < M) ∧ (0 < (p.2 : ℕ) ∧ (p.2 : ℕ) + 1 < M) then 1 else 0
theorem interiorMaskVec2D_def (M : ℕ) (p : Fin M × Fin M) : interiorMaskVec2D M p =
    if (0 < (p.1 : ℕ) ∧ (p.1 : ℕ) + 1 < M) ∧ (0 < (p.2 : ℕ) ∧ (p.2 : ℕ) + 1 < M) then 1 else 0 :=
  rfl
@[simp, grind =] theorem interiorMaskVec2D_apply (M : ℕ) (p : Fin M × Fin M) :
    interiorMaskVec2D M p =
      if (0 < (p.1 : ℕ) ∧ (p.1 : ℕ) + 1 < M) ∧ (0 < (p.2 : ℕ) ∧ (p.2 : ℕ) + 1 < M) then 1 else 0 :=
  rfl

/-- Diagonal binary boundary mask `Matrix.diagonal (interiorMaskVec2D M)` on `Fin M × Fin M`. -/
def interiorMask2D (M : ℕ) : Matrix (Fin M × Fin M) (Fin M × Fin M) ℝ :=
  Matrix.diagonal (interiorMaskVec2D M)
theorem interiorMask2D_def (M : ℕ) : interiorMask2D M = Matrix.diagonal (interiorMaskVec2D M) := rfl
@[simp, grind =] theorem interiorMask2D_apply (M : ℕ) (p q : Fin M × Fin M) :
    interiorMask2D M p q = if p = q then interiorMaskVec2D M p else 0 := by
  rw [interiorMask2D_def, Matrix.diagonal_apply]

/-- `interiorMask2D M` is a binary boundary mask for every `M : ℕ`. -/
theorem isBinaryMask_interiorMask2D (M : ℕ) : IsBinaryMask (interiorMask2D M) := by
  refine isBinaryMask_iff.mpr ⟨interiorMaskVec2D M, isBinaryMaskVec_iff.mpr fun p ↦ ?_,
    interiorMask2D_def M⟩
  by_cases hp : (0 < (p.1 : ℕ) ∧ (p.1 : ℕ) + 1 < M) ∧ (0 < (p.2 : ℕ) ∧ (p.2 : ℕ) + 1 < M) <;>
    simp [hp]

/-- For every grid dimension `3 ≤ M`, `interiorMask2D M` has Euclidean operator norm equal to `1`.
-/
theorem l2_opNorm_interiorMask2D {M : ℕ} (hM : 3 ≤ M) : ‖interiorMask2D M‖ = 1 :=
  (isBinaryMask_interiorMask2D M).l2_opNorm_eq_one_iff.mpr
    ⟨(⟨1, by omega⟩, ⟨1, by omega⟩), by simp [show (1 : ℕ) + 1 < M by omega]⟩

/-- Every off-diagonal 2D advection-diffusion stencil has zero main diagonal. -/
theorem diag_offDiagStencil_advDiff2DOps (M : ℕ) (i : Fin 4) :
    Matrix.diag (offDiagStencil (advDiff2DOps M i) (advDiff2DCenters i)) = 0 := by
  refine diag_offDiagStencil_eq_zero fun ⟨p, q⟩ ↦ ?_; fin_cases i <;> simp

private lemma l2_opNorm_kronecker_one_right {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) :
    ‖A ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ)‖ ≤ ‖A‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg A) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg A) (norm_nonneg x))).mp ?_
  change ‖(A ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ)).toEuclideanLin x‖ ^ 2 ≤ (‖A‖ * ‖x‖) ^ 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Matrix.toLpLin_apply, Real.norm_eq_abs, sq_abs]
  have hrow : ∀ i₂ i₁ : Fin M, ((A ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ)) *ᵥ x.ofLp) (i₁, i₂) =
      (A *ᵥ fun j₁ ↦ x.ofLp (j₁, i₂)) i₁ := fun i₂ i₁ ↦ by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
      Matrix.one_apply]
    rw [Finset.sum_comm, Finset.sum_eq_single i₂]
    · simp
    · intro j₂ _ hj₂; exact Finset.sum_eq_zero fun j₁ _ ↦ by simp [hj₂.symm]
    · simp
  have hcol : ∀ i₂ : Fin M,
      ∑ i₁ : Fin M, (((A ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ)) *ᵥ x.ofLp) (i₁, i₂)) ^ 2 ≤
        ‖A‖ ^ 2 * ∑ j₁ : Fin M, (x.ofLp (j₁, i₂)) ^ 2 := fun i₂ ↦ by
    simp_rw [hrow i₂]
    let y : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 fun j₁ ↦ x.ofLp (j₁, i₂)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (A.l2_opNorm_mulVec y) 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
    simpa [Matrix.toLpLin_apply, Real.norm_eq_abs, sq_abs, y] using hsq
  calc
    ∑ p : Fin M × Fin M, (((A ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ)) *ᵥ x.ofLp) p) ^ 2
        = ∑ i₂ : Fin M, ∑ i₁ : Fin M,
            (((A ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ)) *ᵥ x.ofLp) (i₁, i₂)) ^ 2 := by
          rw [Fintype.sum_prod_type, Finset.sum_comm]
    _ ≤ ∑ i₂ : Fin M, ‖A‖ ^ 2 * ∑ j₁ : Fin M, (x.ofLp (j₁, i₂)) ^ 2 :=
          Finset.sum_le_sum fun i₂ _ ↦ hcol i₂
    _ = ‖A‖ ^ 2 * ∑ p : Fin M × Fin M, (x.ofLp p) ^ 2 := by
          rw [← Finset.mul_sum, Fintype.sum_prod_type, Finset.sum_comm]

private lemma l2_opNorm_one_kronecker_left {M : ℕ} (B : Matrix (Fin M) (Fin M) ℝ) :
    ‖(1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ B‖ ≤ ‖B‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg B) fun x ↦ ?_
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg B) (norm_nonneg x))).mp ?_
  change ‖((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ B).toEuclideanLin x‖ ^ 2 ≤ (‖B‖ * ‖x‖) ^ 2
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  simp only [Matrix.toLpLin_apply, Real.norm_eq_abs, sq_abs]
  have hrow : ∀ i₁ i₂ : Fin M, (((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ B) *ᵥ x.ofLp) (i₁, i₂) =
      (B *ᵥ fun j₂ ↦ x.ofLp (i₁, j₂)) i₂ := fun i₁ i₂ ↦ by
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single i₁]
    · simp
    · intro j₁ _ hj₁; exact Finset.sum_eq_zero fun j₂ _ ↦ by simp [hj₁.symm]
    · simp
  have hrow_sum : ∀ i₁ : Fin M,
      ∑ i₂ : Fin M, ((((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ B) *ᵥ x.ofLp) (i₁, i₂)) ^ 2 ≤
        ‖B‖ ^ 2 * ∑ j₂ : Fin M, (x.ofLp (i₁, j₂)) ^ 2 := fun i₁ ↦ by
    simp_rw [hrow i₁]
    let y : EuclideanSpace ℝ (Fin M) := WithLp.toLp 2 fun j₂ ↦ x.ofLp (i₁, j₂)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (B.l2_opNorm_mulVec y) 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at hsq
    simpa [Matrix.toLpLin_apply, Real.norm_eq_abs, sq_abs, y] using hsq
  calc
    ∑ p : Fin M × Fin M, ((((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ B) *ᵥ x.ofLp) p) ^ 2
        = ∑ i₁ : Fin M, ∑ i₂ : Fin M,
            ((((1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ B) *ᵥ x.ofLp) (i₁, i₂)) ^ 2 := by
          rw [Fintype.sum_prod_type]
    _ ≤ ∑ i₁ : Fin M, ‖B‖ ^ 2 * ∑ j₂ : Fin M, (x.ofLp (i₁, j₂)) ^ 2 :=
          Finset.sum_le_sum fun i₁ _ ↦ hrow_sum i₁
    _ = ‖B‖ ^ 2 * ∑ p : Fin M × Fin M, (x.ofLp p) ^ 2 := by
          rw [← Finset.mul_sum, Fintype.sum_prod_type]

/-- Quantitative stencil-norm bound on the 2D advection-diffusion discretization:
`∑ i : Fin 4, ‖offDiagStencil (advDiff2DOps M i) (advDiff2DCenters i)‖ ≤ 6`. -/
theorem sum_offDiagStencil_norm_advDiff2DOps_le_six (M : ℕ) :
    ∑ i : Fin 4, ‖offDiagStencil (advDiff2DOps M i) (advDiff2DCenters i)‖ ≤ 6 := by
  have h0 : ‖offDiagStencil (advDiff2DOps M 0) (advDiff2DCenters 0)‖ ≤ 1 := by
    rw [advDiff2DOps_zero, advDiff2DCenters_zero, offDiagStencil_def, zero_smul, sub_zero]
    exact (l2_opNorm_kronecker_one_right _).trans (l2_opNorm_centralFirstDiff1D_le_one M)
  have h1 : ‖offDiagStencil (advDiff2DOps M 1) (advDiff2DCenters 1)‖ ≤ 1 := by
    rw [advDiff2DOps_one, advDiff2DCenters_one, offDiagStencil_def, zero_smul, sub_zero]
    exact (l2_opNorm_one_kronecker_left _).trans (l2_opNorm_centralFirstDiff1D_le_one M)
  have h2 : ‖offDiagStencil (advDiff2DOps M 2) (advDiff2DCenters 2)‖ ≤ 2 := by
    have heq : offDiagStencil (advDiff2DOps M 2) (advDiff2DCenters 2) =
        offDiagStencil (centralSecondDiff1D M) (-2) ⊗ₖ (1 : Matrix (Fin M) (Fin M) ℝ) := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp only [advDiff2DOps_two, advDiff2DCenters_two, offDiagStencil_apply,
        Matrix.kronecker_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases h12 : i₁ = j₁ <;> by_cases h22 : i₂ = j₂ <;> simp [h12, h22]
    rw [heq]
    exact (l2_opNorm_kronecker_one_right _).trans
      (l2_opNorm_offDiagStencil_centralSecondDiff1D_le_two M)
  have h3 : ‖offDiagStencil (advDiff2DOps M 3) (advDiff2DCenters 3)‖ ≤ 2 := by
    have heq : offDiagStencil (advDiff2DOps M 3) (advDiff2DCenters 3) =
        (1 : Matrix (Fin M) (Fin M) ℝ) ⊗ₖ offDiagStencil (centralSecondDiff1D M) (-2) := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp only [advDiff2DOps_three, advDiff2DCenters_three, offDiagStencil_apply,
        Matrix.kronecker_apply, Matrix.one_apply, Prod.mk.injEq]
      by_cases h12 : i₁ = j₁ <;> by_cases h22 : i₂ = j₂ <;> simp [h12, h22]
    rw [heq]
    exact (l2_opNorm_one_kronecker_left _).trans
      (l2_opNorm_offDiagStencil_centralSecondDiff1D_le_two M)
  rw [Fin.sum_univ_four]; linarith

/-- Intended-domain joint non-vacuity for the 2D central-difference advection-diffusion solver on
`Fin M × Fin M` for every grid size `3 ≤ M`, nonzero parameter tuple `(vx, vy, κxx, κyy)`, spatial
step `0 < dx`, and implicitness weight `θ ∈ Set.Ioc 0 1`, with nontrivial learned operator
`H i = offDiagStencil (advDiff2DOps M i) (advDiff2DCenters i)`: there exists `dt > 0` achieving
diagonal invertibility, the `H`-adjusted reciprocal step-size bound, strict contraction speedup
`0 < ‖L'‖ < ‖L‖ < 1`, and simultaneous validity of both `semiImplicitIter` and `neuralIter`
converging to the unique solution of the semi-implicit 2D advection-diffusion step. -/
theorem advectionDiffusion2D_joint_nonvacuity {M : ℕ} (hM : 3 ≤ M) (vx vy κxx κyy : ℝ)
    (hvx_or : vx ≠ 0 ∨ vy ≠ 0 ∨ κxx ≠ 0 ∨ κyy ≠ 0) {dx θ : ℝ} (hdx : 0 < dx)
    (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) :
    let D := advDiff2DOps M; let a := advDiff2DCoeffs M vx vy κxx κyy
    let d := advDiff2DCenters; let p := advDiff2DOrders; let G := interiorMask2D M
    let H : Fin 4 → Matrix (Fin M × Fin M) (Fin M × Fin M) ℝ := fun i ↦ offDiagStencil (D i) (d i)
    H ≠ 0 ∧ 0 < neuralAdjustedStencilSum D d H ∧
      ∃ dt > 0,
        IsUnit (semiImplicitDiagMatrix a d p dx dt θ) ∧
          (∀ i : Fin 4, ‖semiImplicitLambda a d p dx dt θ i‖ <
            1 / neuralAdjustedStencilSum D d H) ∧
          0 < ‖semiImplicitIterMatrix D a d p G dx dt θ‖ ∧
          ‖neuralIterMatrix D a d p G dx dt θ H‖ < ‖semiImplicitIterMatrix D a d p G dx dt θ‖ ∧
          ‖semiImplicitIterMatrix D a d p G dx dt θ‖ < 1 ∧
          ∀ u_t bNext : Fin M × Fin M → ℝ,
            let uStar := (1 - semiImplicitIterMatrix D a d p G dx dt θ)⁻¹ *ᵥ
              semiImplicitIterConst D a d p G dx dt θ u_t bNext
            IsValidIterator (semiImplicitIter D a d p G dx dt θ u_t bNext) uStar ∧
              IsValidIterator (neuralIter D a d p G dx dt θ u_t bNext H) uStar ∧
              G *ᵥ ((1 / dt) • (uStar - u_t)) =
                G *ᵥ (θ • spatialOp D a p dx uStar + (1 - θ) • spatialOp D a p dx u_t) ∧
              (1 - G) *ᵥ uStar = (1 - G) *ᵥ bNext := by
  intro D a d p G H
  have hG : IsBinaryMask G := isBinaryMask_interiorMask2D M
  have hH0_entry : H 0 (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨1, by omega⟩, ⟨0, by omega⟩) = 1 / 2 := by
    simp [H, D, d, offDiagStencil_apply]
  have hH_ne : H ≠ 0 := fun h0 ↦ by
    have h00 : H 0 (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨1, by omega⟩, ⟨0, by omega⟩) = 0 := by
      rw [h0]; rfl
    rw [hH0_entry] at h00; norm_num at h00
  have hH0_norm_pos : 0 < ‖H 0‖ := norm_pos_iff.mpr fun h0 ↦ by
    have h00 : H 0 (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨1, by omega⟩, ⟨0, by omega⟩) = 0 := by
      rw [h0]; rfl
    rw [hH0_entry] at h00; norm_num at h00
  have hAdj_eq : neuralAdjustedStencilSum D d H = ∑ j : Fin 4, ‖offDiagStencil (D j) (d j)‖ := by
    rw [neuralAdjustedStencilSum_def]; exact Finset.sum_congr rfl fun j _ ↦ by simp [H]
  have hOff_pos : 0 < ∑ j : Fin 4, ‖offDiagStencil (D j) (d j)‖ :=
    lt_of_lt_of_le hH0_norm_pos
      (Finset.single_le_sum (f := fun j : Fin 4 ↦ ‖offDiagStencil (D j) (d j)‖)
        (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ 0))
  have hAdj_pos : 0 < neuralAdjustedStencilSum D d H := hAdj_eq.symm ▸ hOff_pos
  obtain ⟨dt₀, hdt₀_pos, hdt₀⟩ :=
    exists_dt_pos_forall_lt_semiImplicitIter_valid D a d p hG 0 0 hdx hθ
  let dt : ℝ := dt₀ / 2
  have hdt_pos : 0 < dt := half_pos hdt₀_pos
  obtain ⟨hUnit, hLam_prod, hL_lt_one, _⟩ := hdt₀ dt ⟨hdt_pos, half_lt_self hdt₀_pos⟩
  have hLam_inv : ∀ i : Fin 4,
      ‖semiImplicitLambda a d p dx dt θ i‖ < 1 / neuralAdjustedStencilSum D d H := fun i ↦
    (lt_div_iff₀ hAdj_pos).mpr (by rw [hAdj_eq]; exact hLam_prod i)
  have hL_pos : 0 < ‖semiImplicitIterMatrix D a d p G dx dt θ‖ := by
    refine norm_pos_iff.mpr fun hL0 ↦ ?_
    let c0 : Fin M × Fin M := (⟨1, by omega⟩, ⟨1, by omega⟩)
    let c1 : Fin M × Fin M := (⟨2, by omega⟩, ⟨1, by omega⟩)
    let c2 : Fin M × Fin M := (⟨1, by omega⟩, ⟨2, by omega⟩)
    let c3 : Fin M × Fin M := (⟨0, by omega⟩, ⟨1, by omega⟩)
    let c4 : Fin M × Fin M := (⟨1, by omega⟩, ⟨0, by omega⟩)
    have hc0_mask : interiorMaskVec2D M c0 = 1 := by
      simp [c0, interiorMaskVec2D, show (1 : ℕ) + 1 < M by omega]
    set den := 1 - θ * dt * (κxx * (-2) / dx ^ 2 + κyy * (-2) / dx ^ 2)
    have hdiag_const : ∀ q : Fin M × Fin M, semiImplicitDiagEntry a d p dx dt θ q = den :=
      fun q ↦ by
      rw [semiImplicitDiagEntry_def, Fin.sum_univ_four]
      change 1 - θ * dt * (vx * 0 / dx ^ 1 + vy * 0 / dx ^ 1 +
        κxx * (-2) / dx ^ 2 + κyy * (-2) / dx ^ 2) = den
      ring
    have hden_ne : den ≠ 0 :=
      hdiag_const c0 ▸ (isUnit_semiImplicitDiagMatrix_iff a d p dx dt θ).mp hUnit c0
    have hL_entry : ∀ q : Fin M × Fin M, semiImplicitIterMatrix D a d p G dx dt θ c0 q =
        ∑ i : Fin 4, (θ * dt * a i c0 / dx ^ p i) / den * offDiagStencil (D i) (d i) c0 q :=
      fun q ↦ by
      rw [semiImplicitIterMatrix_def, show G = interiorMask2D M from rfl, interiorMask2D_def,
        Matrix.diagonal_mul, hc0_mask, one_mul, Matrix.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [semiImplicitLambda_eq_diagonal hUnit i, Matrix.diagonal_mul, hdiag_const c0]
    have h01 : (θ * dt * vx / dx) / den * (1 / 2) + (θ * dt * κxx / dx ^ 2) / den * 1 = 0 := by
      have h : semiImplicitIterMatrix D a d p G dx dt θ c0 c1 = 0 := by rw [hL0]; rfl
      rw [hL_entry c1, Fin.sum_univ_four] at h
      simpa [D, d, a, p, c0, c1, offDiagStencil_apply] using h
    have h02 : (θ * dt * vy / dx) / den * (1 / 2) + (θ * dt * κyy / dx ^ 2) / den * 1 = 0 := by
      have h : semiImplicitIterMatrix D a d p G dx dt θ c0 c2 = 0 := by rw [hL0]; rfl
      rw [hL_entry c2, Fin.sum_univ_four] at h
      simpa [D, d, a, p, c0, c2, offDiagStencil_apply] using h
    have h03 : (θ * dt * vx / dx) / den * (-(1 / 2)) + (θ * dt * κxx / dx ^ 2) / den * 1 = 0 := by
      have h : semiImplicitIterMatrix D a d p G dx dt θ c0 c3 = 0 := by rw [hL0]; rfl
      rw [hL_entry c3, Fin.sum_univ_four] at h
      simpa [D, d, a, p, c0, c3, offDiagStencil_apply] using h
    have h04 : (θ * dt * vy / dx) / den * (-(1 / 2)) + (θ * dt * κyy / dx ^ 2) / den * 1 = 0 := by
      have h : semiImplicitIterMatrix D a d p G dx dt θ c0 c4 = 0 := by rw [hL0]; rfl
      rw [hL_entry c4, Fin.sum_univ_four] at h
      simpa [D, d, a, p, c0, c4, offDiagStencil_apply] using h
    have hθdt_ne : θ * dt ≠ 0 := mul_ne_zero hθ.1.ne' hdt_pos.ne'
    have hcancel : ∀ (c r : ℝ), r ≠ 0 → (θ * dt * c / r) / den = 0 → c = 0 := fun c r hr h ↦
      (mul_eq_zero.mp (((div_eq_zero_iff.mp h).resolve_right hden_ne |>
        div_eq_zero_iff.mp).resolve_right hr)).resolve_left hθdt_ne
    rcases hvx_or with h | h | h | h
    · exact h (hcancel vx dx hdx.ne' (by linarith))
    · exact h (hcancel vy dx hdx.ne' (by linarith))
    · exact h (hcancel κxx (dx ^ 2) (pow_ne_zero 2 hdx.ne') (by linarith))
    · exact h (hcancel κyy (dx ^ 2) (pow_ne_zero 2 hdx.ne') (by linarith))
  have hSpeedup : ‖neuralIterMatrix D a d p G dx dt θ H‖ <
      ‖semiImplicitIterMatrix D a d p G dx dt θ‖ := by
    rw [neuralIterMatrix_offDiagStencil, sq]
    exact (Matrix.l2_opNorm_mul _ _).trans_lt (mul_lt_of_lt_one_right hL_pos hL_lt_one)
  refine ⟨hH_ne, hAdj_pos, dt, hdt_pos, hUnit, hLam_inv, hL_pos, hSpeedup, hL_lt_one,
    fun u_t bNext ↦ ?_⟩
  have hPsi := (isValidIterator_semiImplicitIter_of_lambda_lt_inv_sum hG u_t bNext hOff_pos
    fun i ↦ by rw [← hAdj_eq]; exact hLam_inv i).2
  have hPDE := (semiImplicitIter_fixedPt_iff_pde_and_boundary hG hdt_pos.ne' hUnit u_t bNext _).mp
    (isValidIterator_iff.mp hPsi).1
  exact ⟨hPsi, isValidIterator_neuralIter_of_lambda_lt_inv_adjusted hG hAdj_pos hLam_inv u_t bNext,
    hPDE.1, hPDE.2⟩

/-- Concrete $64 \times 64$ experimental mesh instantiation (`M = 64`, `vx = 1 ∈ [-2, 2]`,
`vy = -1 ∈ [-2, 2]`, `κxx = 1/2 ∈ [0.2, 0.8]`, `κyy = 1/2 ∈ [0.2, 0.8]`, `dx = 0.098`, `θ = 0.9`)
verifying joint non-vacuity of the semi-implicit and neural solver guarantees on the 2D linear
advection-diffusion discretization. -/
theorem advectionDiffusion2D_mesh64_witness :
    let vx : ℝ := 1; let vy : ℝ := -1; let κxx : ℝ := 1 / 2; let κyy : ℝ := 1 / 2
    let dx : ℝ := 98 / 1000; let θ : ℝ := 9 / 10
    let D := advDiff2DOps 64; let a := advDiff2DCoeffs 64 vx vy κxx κyy
    let d := advDiff2DCenters; let p := advDiff2DOrders; let G := interiorMask2D 64
    let H : Fin 4 → Matrix (Fin 64 × Fin 64) (Fin 64 × Fin 64) ℝ :=
      fun i ↦ offDiagStencil (D i) (d i)
    vx ∈ Set.Icc (-2 : ℝ) 2 ∧ vy ∈ Set.Icc (-2 : ℝ) 2 ∧
      κxx ∈ Set.Icc (1 / 5 : ℝ) (4 / 5) ∧ κyy ∈ Set.Icc (1 / 5 : ℝ) (4 / 5) ∧
      θ ∈ Set.Ioc (0 : ℝ) 1 ∧ IsBinaryMask G ∧ ‖G‖ = 1 ∧ H ≠ 0 ∧
      0 < neuralAdjustedStencilSum D d H ∧
      ∃ dt > 0,
        IsUnit (semiImplicitDiagMatrix a d p dx dt θ) ∧
          (∀ i : Fin 4, ‖semiImplicitLambda a d p dx dt θ i‖ <
            1 / neuralAdjustedStencilSum D d H) ∧
          0 < ‖semiImplicitIterMatrix D a d p G dx dt θ‖ ∧
          ‖neuralIterMatrix D a d p G dx dt θ H‖ < ‖semiImplicitIterMatrix D a d p G dx dt θ‖ ∧
          ‖semiImplicitIterMatrix D a d p G dx dt θ‖ < 1 ∧
          ∀ u_t bNext : Fin 64 × Fin 64 → ℝ,
            let uStar := (1 - semiImplicitIterMatrix D a d p G dx dt θ)⁻¹ *ᵥ
              semiImplicitIterConst D a d p G dx dt θ u_t bNext
            IsValidIterator (semiImplicitIter D a d p G dx dt θ u_t bNext) uStar ∧
              IsValidIterator (neuralIter D a d p G dx dt θ u_t bNext H) uStar ∧
              G *ᵥ ((1 / dt) • (uStar - u_t)) =
                G *ᵥ (θ • spatialOp D a p dx uStar + (1 - θ) • spatialOp D a p dx u_t) ∧
              (1 - G) *ᵥ uStar = (1 - G) *ᵥ bNext := by
  intro vx vy κxx κyy dx θ D a d p G H
  have hJoint := advectionDiffusion2D_joint_nonvacuity (M := 64) (by norm_num) vx vy κxx κyy
    (Or.inl one_ne_zero) (dx := dx) (θ := θ) (by norm_num [dx])
    ⟨by norm_num [θ], by norm_num [θ]⟩
  exact ⟨⟨by norm_num [vx], by norm_num [vx]⟩, ⟨by norm_num [vy], by norm_num [vy]⟩,
    ⟨by norm_num [κxx], by norm_num [κxx]⟩, ⟨by norm_num [κyy], by norm_num [κyy]⟩,
    ⟨by norm_num [θ], by norm_num [θ]⟩,
    isBinaryMask_interiorMask2D 64, l2_opNorm_interiorMask2D (M := 64) (by norm_num), hJoint⟩

end AdvectionDiffusion2D


end Papers.arxiv_2109_01467
