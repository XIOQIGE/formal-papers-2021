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

public import Papers.arxiv_2109_01467.NonlinearIMEX

import Papers.arxiv_2109_01467.Convergence

/-!
# 3D Fisher–Kolmogorov Tumor-Growth Reaction-Diffusion IMEX Model

Spatially varying white- and gray-matter brain-tissue diffusivity and phase fields, logistic
Fisher–Kolmogorov proliferation operator, 3D Kronecker second-difference operators on
`Fin M × Fin M × Fin M`, and joint intended-domain non-vacuity and multi-step rollout loss
convergence on the $129 \times 129 \times 129$ experimental voxel grid.

## Main declarations

* **Brain-tissue diffusivity, phase field, and logistic reaction operator**:
  `Papers.arxiv_2109_01467.tumorDiffusivity`,
  `Papers.arxiv_2109_01467.tumorDiffusivity_nonneg`,
  `Papers.arxiv_2109_01467.tumorDiffusivity_pos_of_pos`,
  `Papers.arxiv_2109_01467.tissuePhaseField`,
  `Papers.arxiv_2109_01467.tissuePhaseField_pos_of_pos`,
  `Papers.arxiv_2109_01467.fisherReaction`,
  `Papers.arxiv_2109_01467.continuous_fisherReaction`,
  `Papers.arxiv_2109_01467.not_exists_linearMap_eq_fisherReaction`.
* **3D voxel grid operators and $129^3$ IMEX rollout convergence witness**:
  `Papers.arxiv_2109_01467.interiorMaskVec3D`, `Papers.arxiv_2109_01467.interiorMask3D`,
  `Papers.arxiv_2109_01467.isBinaryMask_interiorMask3D`,
  `Papers.arxiv_2109_01467.l2_opNorm_interiorMask3D`,
  `Papers.arxiv_2109_01467.fisher3DStencil1D`,
  `Papers.arxiv_2109_01467.isToeplitzMatrix_fisher3DStencil1D`,
  `Papers.arxiv_2109_01467.fisher3DDiffusionOps`,
  `Papers.arxiv_2109_01467.isSymm_fisher3DDiffusionOps`,
  `Papers.arxiv_2109_01467.diag_offDiagStencil_fisher3DDiffusionOps`,
  `Papers.arxiv_2109_01467.fisherKolmogorov3D_imex_witness`,
  `Papers.arxiv_2109_01467.fisherKolmogorov3D_voxel129_nonvacuity`.

## Source correspondence

Formalizes Section 3.2 (`03_experiments.tex:72-125`, `\label{exp:3d}`, Eqs. 18–23) of
`arXiv:2109.01467v1`.
-/

@[expose] public section

open Filter
open scoped BigOperators Matrix Topology Matrix.Norms.L2Operator Kronecker

namespace Papers.arxiv_2109_01467

private lemma isValidIterator_imexNeuralIter_of_l2_opNorm_lt_one_aux {ι : Type*} [Fintype ι]
    [DecidableEq ι] {N : ℕ} {D : Fin N → Matrix ι ι ℝ} {a : Fin N → ι → ℝ} {d : Fin N → ℝ}
    {p : Fin N → ℕ} (nonlinOp : (ι → ℝ) → (ι → ℝ)) {G : Matrix ι ι ℝ} {dx dt θ : ℝ}
    {H : Fin N → Matrix ι ι ℝ} (hL : ‖semiImplicitIterMatrix D a d p G dx dt θ‖ < 1)
    (hL' : ‖neuralIterMatrix D a d p G dx dt θ H‖ < 1) (u_t bNext : ι → ℝ) :
    IsValidIterator (imexNeuralIter D a d p nonlinOp G dx dt θ u_t bNext H)
      ((1 - semiImplicitIterMatrix D a d p G dx dt θ)⁻¹ *ᵥ
        imexIterConst D a d p nonlinOp G dx dt θ u_t bNext) := by
  have hPsi := isValidIterator_affineIter_inv_one_sub ((perronRoot_le_l2_opNorm _).trans_lt hL)
    (imexIterConst D a d p nonlinOp G dx dt θ u_t bNext)
  have hfix : imexSemiImplicitIter D a d p nonlinOp G dx dt θ u_t bNext
      ((1 - semiImplicitIterMatrix D a d p G dx dt θ)⁻¹ *ᵥ
        imexIterConst D a d p nonlinOp G dx dt θ u_t bNext) =
      (1 - semiImplicitIterMatrix D a d p G dx dt θ)⁻¹ *ᵥ
        imexIterConst D a d p nonlinOp G dx dt θ u_t bNext := by
    rw [imexSemiImplicitIter_def]; exact (isValidIterator_iff.mp hPsi).1
  exact (isValidIterator_imexNeuralIter_iff_perronRoot_lt_one H hfix).mpr
    ((perronRoot_le_l2_opNorm _).trans_lt hL')

/-! ### 3. 3D Fisher–Kolmogorov reaction-diffusion tumor-growth model and voxel non-vacuity -/

section FisherFields

variable {ι : Type*}

/-- Brain-tissue tumor diffusivity `pw x * (10 * κg) + pg x * κg` combining white-matter fraction
`pw` (at rate `10 * κg`) and gray-matter fraction `pg` (at rate `κg`). -/
def tumorDiffusivity (pw pg : ι → ℝ) (κg : ℝ) (x : ι) : ℝ := pw x * (10 * κg) + pg x * κg
theorem tumorDiffusivity_def (pw pg : ι → ℝ) (κg : ℝ) (x : ι) :
    tumorDiffusivity pw pg κg x = pw x * (10 * κg) + pg x * κg := rfl
@[simp, grind =] theorem tumorDiffusivity_apply (pw pg : ι → ℝ) (κg : ℝ) (x : ι) :
    tumorDiffusivity pw pg κg x = pw x * (10 * κg) + pg x * κg := rfl

/-- `tumorDiffusivity` is nonnegative whenever `0 ≤ pw x`, `0 ≤ pg x`, and `0 ≤ κg`. -/
theorem tumorDiffusivity_nonneg {pw pg : ι → ℝ} {κg : ℝ} {x : ι}
    (hpw : 0 ≤ pw x) (hpg : 0 ≤ pg x) (hκ : 0 ≤ κg) : 0 ≤ tumorDiffusivity pw pg κg x := by
  rw [tumorDiffusivity_apply]; positivity

/-- `tumorDiffusivity` is strictly positive whenever `0 ≤ pw x`, `0 < pg x`, and `0 < κg`. -/
theorem tumorDiffusivity_pos_of_pos {pw pg : ι → ℝ} {κg : ℝ} {x : ι}
    (hpw : 0 ≤ pw x) (hpg : 0 < pg x) (hκ : 0 < κg) : 0 < tumorDiffusivity pw pg κg x := by
  rw [tumorDiffusivity_apply]; exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos hpg hκ)

/-- Brain-tissue diffuse-domain phase field `pw x + pg x` summing white- and gray-matter fractions.
-/
def tissuePhaseField (pw pg : ι → ℝ) (x : ι) : ℝ := pw x + pg x
theorem tissuePhaseField_def (pw pg : ι → ℝ) (x : ι) :
    tissuePhaseField pw pg x = pw x + pg x := rfl
@[simp, grind =] theorem tissuePhaseField_apply (pw pg : ι → ℝ) (x : ι) :
    tissuePhaseField pw pg x = pw x + pg x := rfl

/-- `tissuePhaseField` is strictly positive whenever `0 ≤ pw x` and `0 < pg x`. -/
theorem tissuePhaseField_pos_of_pos {pw pg : ι → ℝ} {x : ι} (hpw : 0 ≤ pw x) (hpg : 0 < pg x) :
    0 < tissuePhaseField pw pg x := by rw [tissuePhaseField_apply]; linarith

/-- Logistic Fisher–Kolmogorov proliferation reaction operator `x ↦ ρ * u x * (1 - u x)`. -/
def fisherReaction (ρ : ℝ) (u : ι → ℝ) (x : ι) : ℝ := ρ * u x * (1 - u x)
theorem fisherReaction_def (ρ : ℝ) (u : ι → ℝ) (x : ι) :
    fisherReaction ρ u x = ρ * u x * (1 - u x) := rfl
@[simp, grind =] theorem fisherReaction_apply (ρ : ℝ) (u : ι → ℝ) (x : ι) :
    fisherReaction ρ u x = ρ * u x * (1 - u x) := rfl
@[simp] theorem fisherReaction_zero (ρ : ℝ) : fisherReaction (ι := ι) ρ 0 = 0 := by ext x; simp
@[simp] theorem fisherReaction_const_one (ρ : ℝ) :
    fisherReaction ρ (fun _ : ι ↦ (1 : ℝ)) = 0 := by ext x; simp

/-- `fisherReaction ρ` is continuous on `ι → ℝ` for the product topology. -/
theorem continuous_fisherReaction (ρ : ℝ) : Continuous (fisherReaction (ι := ι) ρ) := by
  refine continuous_pi fun x ↦ ?_; simp only [fisherReaction_apply]; fun_prop

/-- On any nonempty grid `ι` with `ρ ≠ 0`, no `ℝ`-linear operator agrees with `fisherReaction ρ`. -/
theorem not_exists_linearMap_eq_fisherReaction [Nonempty ι] {ρ : ℝ} (hρ : ρ ≠ 0) :
    ¬ ∃ L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ), ⇑L = fisherReaction ρ := by
  rintro ⟨L, hL⟩; obtain ⟨x₀⟩ := ‹Nonempty ι›
  have h1 : L (fun _ ↦ 1) = 0 := by rw [hL, fisherReaction_const_one]
  have hhalf := congr_fun (L.map_smul (1 / 2 : ℝ) (fun _ : ι ↦ (1 : ℝ))) x₀
  rw [h1, smul_zero, hL] at hhalf
  simp only [fisherReaction_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hhalf
  exact hρ (by linarith)

end FisherFields

section Fisher3DGrid

/-- Binary interior indicator on `Fin M × Fin M × Fin M`, equal to `1` on strictly interior voxels
`0 < x, y, z < M - 1` and `0` on the boundary shell. -/
def interiorMaskVec3D (M : ℕ) (q : Fin M × Fin M × Fin M) : ℝ :=
  if 0 < (q.1 : ℕ) ∧ (q.1 : ℕ) + 1 < M ∧ 0 < (q.2.1 : ℕ) ∧ (q.2.1 : ℕ) + 1 < M ∧
      0 < (q.2.2 : ℕ) ∧ (q.2.2 : ℕ) + 1 < M then 1 else 0
theorem interiorMaskVec3D_def (M : ℕ) (q : Fin M × Fin M × Fin M) : interiorMaskVec3D M q =
    if 0 < (q.1 : ℕ) ∧ (q.1 : ℕ) + 1 < M ∧ 0 < (q.2.1 : ℕ) ∧ (q.2.1 : ℕ) + 1 < M ∧
        0 < (q.2.2 : ℕ) ∧ (q.2.2 : ℕ) + 1 < M then 1 else 0 := rfl
@[simp, grind =] theorem interiorMaskVec3D_apply (M : ℕ) (q : Fin M × Fin M × Fin M) :
    interiorMaskVec3D M q =
      if 0 < (q.1 : ℕ) ∧ (q.1 : ℕ) + 1 < M ∧ 0 < (q.2.1 : ℕ) ∧ (q.2.1 : ℕ) + 1 < M ∧
          0 < (q.2.2 : ℕ) ∧ (q.2.2 : ℕ) + 1 < M then 1 else 0 := rfl

/-- Diagonal binary boundary mask on `Fin M × Fin M × Fin M`. -/
def interiorMask3D (M : ℕ) : Matrix (Fin M × Fin M × Fin M) (Fin M × Fin M × Fin M) ℝ :=
  Matrix.diagonal (interiorMaskVec3D M)
theorem interiorMask3D_def (M : ℕ) : interiorMask3D M = Matrix.diagonal (interiorMaskVec3D M) := rfl
@[simp, grind =] theorem interiorMask3D_apply (M : ℕ) (p q : Fin M × Fin M × Fin M) :
    interiorMask3D M p q = if p = q then interiorMaskVec3D M p else 0 := by
  rw [interiorMask3D_def, Matrix.diagonal_apply]

/-- `interiorMask3D M` is a binary boundary mask for every grid dimension `M : ℕ`. -/
theorem isBinaryMask_interiorMask3D (M : ℕ) : IsBinaryMask (interiorMask3D M) := by
  rw [isBinaryMask_def]; refine ⟨interiorMaskVec3D M, fun q ↦ ?_, interiorMask3D_def M⟩
  by_cases hq : 0 < (q.1 : ℕ) ∧ (q.1 : ℕ) + 1 < M ∧ 0 < (q.2.1 : ℕ) ∧ (q.2.1 : ℕ) + 1 < M ∧
      0 < (q.2.2 : ℕ) ∧ (q.2.2 : ℕ) + 1 < M <;> simp [hq]

/-- Whenever `3 ≤ M`, `interiorMask3D M` has Euclidean `L²` operator norm equal to `1`. -/
theorem l2_opNorm_interiorMask3D {M : ℕ} (hM : 3 ≤ M) : ‖interiorMask3D M‖ = 1 := by
  refine (isBinaryMask_interiorMask3D M).l2_opNorm_eq_one_iff.mpr ?_
  let c : Fin M := ⟨1, by omega⟩
  refine ⟨(c, c, c), ?_⟩; simp only [interiorMask3D_apply, ite_true, interiorMaskVec3D_apply, c]
  rw [ite_eq_left_iff]; intro h; exfalso; omega

/-- One-dimensional `M × M` second-order central-difference Toeplitz stencil. -/
def fisher3DStencil1D (M : ℕ) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.of fun i j : Fin M ↦
    if i = j then -2 else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then 1 else 0
theorem fisher3DStencil1D_def (M : ℕ) : fisher3DStencil1D M = Matrix.of fun i j : Fin M ↦
    if i = j then -2 else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then 1 else 0 := rfl
@[simp, grind =] theorem fisher3DStencil1D_apply (M : ℕ) (i j : Fin M) : fisher3DStencil1D M i j =
    if i = j then -2 else if (i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ) then 1 else 0 := rfl

/-- `fisher3DStencil1D M` is a Toeplitz matrix for every `M : ℕ`. -/
theorem isToeplitzMatrix_fisher3DStencil1D (M : ℕ) : IsToeplitzMatrix (fisher3DStencil1D M) := by
  rw [isToeplitzMatrix_def]
  refine ⟨fun k ↦ if k = 0 then -2 else if k = 1 ∨ k = -1 then 1 else 0, fun i j ↦ ?_⟩
  have heq0 : ((j : ℤ) - (i : ℤ) = 0) ↔ i = j := by
    rw [sub_eq_zero, Nat.cast_inj, Fin.ext_iff, eq_comm]
  have heq1 : ((j : ℤ) - (i : ℤ) = 1 ∨ (j : ℤ) - (i : ℤ) = -1) ↔
      ((i : ℕ) + 1 = (j : ℕ) ∨ (j : ℕ) + 1 = (i : ℕ)) := by omega
  simp [fisher3DStencil1D_apply, heq0, heq1]

private lemma isSymm_fisher3DStencil1D (M : ℕ) : (fisher3DStencil1D M).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, fisher3DStencil1D_apply]
  by_cases hij : j = i
  · subst hij; simp
  · simp [hij, Ne.symm hij, or_comm]

/-- Three-dimensional directional second-difference operators `(S ⊗ₖ (1 ⊗ₖ 1), 1 ⊗ₖ (S ⊗ₖ 1),
1 ⊗ₖ (1 ⊗ₖ S))` on `Fin M × Fin M × Fin M`, where `S = fisher3DStencil1D M`. -/
def fisher3DDiffusionOps (M : ℕ) :
    Fin 3 → Matrix (Fin M × Fin M × Fin M) (Fin M × Fin M × Fin M) ℝ
  | 0 => fisher3DStencil1D M ⊗ₖ (1 ⊗ₖ 1)
  | 1 => 1 ⊗ₖ (fisher3DStencil1D M ⊗ₖ 1)
  | 2 => 1 ⊗ₖ (1 ⊗ₖ fisher3DStencil1D M)
@[simp] theorem fisher3DDiffusionOps_zero (M : ℕ) :
    fisher3DDiffusionOps M 0 = fisher3DStencil1D M ⊗ₖ (1 ⊗ₖ 1) := rfl
@[simp] theorem fisher3DDiffusionOps_one (M : ℕ) :
    fisher3DDiffusionOps M 1 = 1 ⊗ₖ (fisher3DStencil1D M ⊗ₖ 1) := rfl
@[simp] theorem fisher3DDiffusionOps_two (M : ℕ) :
    fisher3DDiffusionOps M 2 = 1 ⊗ₖ (1 ⊗ₖ fisher3DStencil1D M) := rfl

/-- Each 3D directional second-difference matrix `fisher3DDiffusionOps M i` is symmetric. -/
theorem isSymm_fisher3DDiffusionOps (M : ℕ) (i : Fin 3) :
    (fisher3DDiffusionOps M i).IsSymm := by
  have hS := (isSymm_fisher3DStencil1D M).eq
  fin_cases i <;> simp [Matrix.IsSymm, ← Matrix.kroneckerMap_transpose, hS]

/-- Subtracting central weight `-2` from each `fisher3DDiffusionOps M i` yields zero diagonal. -/
theorem diag_offDiagStencil_fisher3DDiffusionOps (M : ℕ) (i : Fin 3) :
    Matrix.diag (offDiagStencil (fisher3DDiffusionOps M i) (-2)) = 0 := by
  refine diag_offDiagStencil_eq_zero fun q ↦ ?_; fin_cases i <;> simp

private lemma l2_opNorm_semiImplicitIterMatrix_fisher3D_pos {M : ℕ} (hM : 3 ≤ M)
    {a : Fin 3 → (Fin M × Fin M × Fin M) → ℝ} (ha_pos : ∀ q, 0 < a 0 q) {dx dt θ : ℝ}
    (hdx : 0 < dx) (hdt : 0 < dt) (hθ : 0 < θ)
    (hUnit : IsUnit (semiImplicitDiagMatrix a (fun _ ↦ -2) (fun _ ↦ 2) dx dt θ))
    (hDiag_pos : ∀ q, 0 < semiImplicitDiagEntry a (fun _ ↦ -2) (fun _ ↦ 2) dx dt θ q) :
    0 < ‖semiImplicitIterMatrix (fisher3DDiffusionOps M) a (fun _ ↦ -2) (fun _ ↦ 2)
      (interiorMask3D M) dx dt θ‖ := by
  refine norm_pos_iff.mpr fun hL0 ↦ ?_
  let c₁ : Fin M := ⟨1, by omega⟩
  let c₀ : Fin M := ⟨0, by omega⟩
  let q₁ : Fin M × Fin M × Fin M := (c₁, c₁, c₁)
  let q₀ : Fin M × Fin M × Fin M := (c₀, c₁, c₁)
  have hq_ne : q₁ ≠ q₀ := fun h ↦ by
    have h1 := congr_arg (fun q : Fin M × Fin M × Fin M ↦ (q.1 : ℕ)) h
    dsimp [q₁, q₀, c₁, c₀] at h1; omega
  have hc_ne : c₁ ≠ c₀ := fun h ↦ by
    have h1 := congr_arg Fin.val h; dsimp [c₁, c₀] at h1; omega
  have hentry : semiImplicitIterMatrix (fisher3DDiffusionOps M) a (fun _ ↦ -2) (fun _ ↦ 2)
      (interiorMask3D M) dx dt θ q₁ q₀ = 0 := by rw [hL0]; rfl
  have hmask1 : interiorMaskVec3D M q₁ = 1 := by
    simp only [interiorMaskVec3D_apply, q₁, c₁]; rw [ite_eq_left_iff]; intro h; exfalso; omega
  have hoff0 : offDiagStencil (fisher3DDiffusionOps M 0) (-2) q₁ q₀ = 1 := by
    simp [offDiagStencil_apply, hq_ne, q₁, q₀, hc_ne, c₁, c₀]
  have hoff1 : offDiagStencil (fisher3DDiffusionOps M 1) (-2) q₁ q₀ = 0 := by
    simp [offDiagStencil_apply, hq_ne, q₁, q₀, Matrix.one_apply_ne hc_ne]
  have hoff2 : offDiagStencil (fisher3DDiffusionOps M 2) (-2) q₁ q₀ = 0 := by
    simp [offDiagStencil_apply, hq_ne, q₁, q₀, Matrix.one_apply_ne hc_ne]
  rw [semiImplicitIterMatrix_def, interiorMask3D_def, Matrix.diagonal_mul, hmask1, one_mul,
    Matrix.sum_apply, Fin.sum_univ_three,
    semiImplicitLambda_eq_diagonal hUnit 0, Matrix.diagonal_mul, hoff0, mul_one,
    semiImplicitLambda_eq_diagonal hUnit 1, Matrix.diagonal_mul, hoff1, mul_zero,
    semiImplicitLambda_eq_diagonal hUnit 2, Matrix.diagonal_mul, hoff2, mul_zero,
    add_zero, add_zero] at hentry
  exact (div_pos (div_pos (mul_pos (mul_pos hθ hdt) (ha_pos q₁)) (pow_pos hdx 2))
    (hDiag_pos q₁)).ne' hentry

/-- Joint intended-domain non-vacuity and multi-step rollout convergence witness for the 3D
Fisher–Kolmogorov tumor-growth IMEX neural solver on `Fin M × Fin M × Fin M` (`3 ≤ M`). -/
theorem fisherKolmogorov3D_imex_witness {M : ℕ} (hM : 3 ≤ M)
    {pw pg : (Fin M × Fin M × Fin M) → ℝ} (hpw : ∀ x, 0 ≤ pw x) (hpg : ∀ x, 0 < pg x)
    {κg ρ dx θ : ℝ} (hκg : 0 < κg) (hρ : 0 < ρ) (hdx : 0 < dx) (hθ : θ ∈ Set.Ioc (0 : ℝ) 1) :
    let D := fisher3DDiffusionOps M
    let a : Fin 3 → (Fin M × Fin M × Fin M) → ℝ := fun _ ↦ tumorDiffusivity pw pg κg
    let d : Fin 3 → ℝ := fun _ ↦ -2
    let p : Fin 3 → ℕ := fun _ ↦ 2
    let G := interiorMask3D M
    let H := fun i ↦ offDiagStencil (D i) (-2)
    (∀ x, 0 < tissuePhaseField pw pg x ∧ 0 < tumorDiffusivity pw pg κg x) ∧
    (¬ ∃ L_lin : ((Fin M × Fin M × Fin M) → ℝ) →ₗ[ℝ] ((Fin M × Fin M × Fin M) → ℝ),
      ⇑L_lin = fisherReaction ρ) ∧ IsBinaryMask G ∧ ‖G‖ = 1 ∧
    ∃ dt > 0, IsUnit (semiImplicitDiagMatrix a d p dx dt θ) ∧
      0 < ‖semiImplicitIterMatrix D a d p G dx dt θ‖ ∧
      ‖neuralIterMatrix D a d p G dx dt θ H‖ < ‖semiImplicitIterMatrix D a d p G dx dt θ‖ ∧
      ‖semiImplicitIterMatrix D a d p G dx dt θ‖ < 1 ∧
      (∀ u_t bNext,
        IsValidIterator (imexNeuralIter D a d p (fisherReaction ρ) G dx dt θ u_t bNext H)
          ((1 - semiImplicitIterMatrix D a d p G dx dt θ)⁻¹ *ᵥ
            imexIterConst D a d p (fisherReaction ρ) G dx dt θ u_t bNext)) ∧
      (∀ (T : ℕ) bSeq u₀,
        Tendsto (fun m : ℕ ↦ rolloutLoss T
          (multiStepImexNeuralRollout D a d p (fisherReaction ρ) G dx dt θ bSeq H m u₀)
          (imexReferenceTrajectory D a d p (fisherReaction ρ) G dx dt θ bSeq u₀))
          atTop (nhds 0) ∧
        Tendsto (fun m : ℕ ↦ rolloutMSELoss T
          (multiStepImexNeuralRollout D a d p (fisherReaction ρ) G dx dt θ bSeq H m u₀)
          (imexReferenceTrajectory D a d p (fisherReaction ρ) G dx dt θ bSeq u₀))
          atTop (nhds 0)) := by
  intro D a d p G H
  have hfields : ∀ x, 0 < tissuePhaseField pw pg x ∧ 0 < tumorDiffusivity pw pg κg x := fun x ↦
    ⟨tissuePhaseField_pos_of_pos (hpw x) (hpg x),
      tumorDiffusivity_pos_of_pos (hpw x) (hpg x) hκg⟩
  let hc0 : Fin M := ⟨0, by omega⟩
  have hnonlin := @not_exists_linearMap_eq_fisherReaction (Fin M × Fin M × Fin M)
    ⟨(hc0, hc0, hc0)⟩ ρ hρ.ne'
  have hG : IsBinaryMask G := isBinaryMask_interiorMask3D M
  obtain ⟨dt₀, hdt₀_pos, hdt₀⟩ :=
    exists_dt_pos_forall_lt_imexSemiImplicitIter_valid D a d p (fisherReaction ρ) hG 0 0 hdx hθ
  let dt := dt₀ / 2
  have hdt_pos : 0 < dt := half_pos hdt₀_pos
  obtain ⟨hUnit, _, hL_lt, _, _⟩ := hdt₀ dt ⟨hdt_pos, half_lt_self hdt₀_pos⟩
  have hDiag_pos : ∀ q, 0 < semiImplicitDiagEntry a d p dx dt θ q := fun q ↦ by
    rw [semiImplicitDiagEntry_def]
    have hsum_neg : ∑ j : Fin 3, a j q * d j / dx ^ p j ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (hfields q).2.le (by norm_num [d])) (pow_pos hdx _).le
    linarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hθ.1.le hdt_pos.le) hsum_neg]
  have hL_pos : 0 < ‖semiImplicitIterMatrix D a d p G dx dt θ‖ :=
    l2_opNorm_semiImplicitIterMatrix_fisher3D_pos hM (fun q ↦ (hfields q).2) hdx hdt_pos hθ.1
      hUnit hDiag_pos
  have hH_norm_le : ‖neuralIterMatrix D a d p G dx dt θ H‖ ≤
      ‖semiImplicitIterMatrix D a d p G dx dt θ‖ ^ 2 := by
    rw [show H = fun i ↦ offDiagStencil (D i) (d i) from rfl, neuralIterMatrix_offDiagStencil,
      sq, sq]
    exact Matrix.l2_opNorm_mul _ _
  have hH_lt_L : ‖neuralIterMatrix D a d p G dx dt θ H‖ <
      ‖semiImplicitIterMatrix D a d p G dx dt θ‖ :=
    hH_norm_le.trans_lt (by rw [sq]; exact mul_lt_of_lt_one_right hL_pos hL_lt)
  have hL'_lt : ‖neuralIterMatrix D a d p G dx dt θ H‖ < 1 := hH_lt_L.trans hL_lt
  have hρ_L := (perronRoot_le_l2_opNorm _).trans_lt hL_lt
  have hρ_L' := (perronRoot_le_l2_opNorm _).trans_lt hL'_lt
  refine ⟨hfields, hnonlin, hG, l2_opNorm_interiorMask3D hM, dt, hdt_pos, hUnit, hL_pos, hH_lt_L,
    hL_lt, fun u_t bNext ↦ isValidIterator_imexNeuralIter_of_l2_opNorm_lt_one_aux
      (fisherReaction ρ) hL_lt hL'_lt u_t bNext,
    fun T bSeq u₀ ↦ ⟨tendsto_rolloutLoss_zero hρ_L hρ_L' (continuous_fisherReaction ρ) T bSeq u₀,
      tendsto_rolloutMSELoss_zero hρ_L hρ_L' (continuous_fisherReaction ρ) T bSeq u₀⟩⟩

/-- Concrete non-vacuity and rollout-loss convergence witness on the `129 × 129 × 129` brain-voxel
grid in fully implicit mode (`θ = 1`). -/
theorem fisherKolmogorov3D_voxel129_nonvacuity
    {pw pg : (Fin 129 × Fin 129 × Fin 129) → ℝ} (hpw : ∀ x, 0 ≤ pw x) (hpg : ∀ x, 0 < pg x)
    {κg ρ dx : ℝ} (hκg : 0 < κg) (hρ : 0 < ρ) (hdx : 0 < dx) :
    let D := fisher3DDiffusionOps 129
    let a : Fin 3 → (Fin 129 × Fin 129 × Fin 129) → ℝ := fun _ ↦ tumorDiffusivity pw pg κg
    let d : Fin 3 → ℝ := fun _ ↦ -2
    let p : Fin 3 → ℕ := fun _ ↦ 2
    let G := interiorMask3D 129
    let H := fun i ↦ offDiagStencil (D i) (-2)
    (∀ x, 0 < tissuePhaseField pw pg x ∧ 0 < tumorDiffusivity pw pg κg x) ∧
    (¬ ∃ L_lin : ((Fin 129 × Fin 129 × Fin 129) → ℝ) →ₗ[ℝ] ((Fin 129 × Fin 129 × Fin 129) → ℝ),
      ⇑L_lin = fisherReaction ρ) ∧ IsBinaryMask G ∧ ‖G‖ = 1 ∧
    ∃ dt > 0, IsUnit (semiImplicitDiagMatrix a d p dx dt 1) ∧
      0 < ‖semiImplicitIterMatrix D a d p G dx dt 1‖ ∧
      ‖neuralIterMatrix D a d p G dx dt 1 H‖ < ‖semiImplicitIterMatrix D a d p G dx dt 1‖ ∧
      ‖semiImplicitIterMatrix D a d p G dx dt 1‖ < 1 ∧
      (∀ u_t bNext,
        IsValidIterator (imexNeuralIter D a d p (fisherReaction ρ) G dx dt 1 u_t bNext H)
          ((1 - semiImplicitIterMatrix D a d p G dx dt 1)⁻¹ *ᵥ
            imexIterConst D a d p (fisherReaction ρ) G dx dt 1 u_t bNext)) ∧
      (∀ (T : ℕ) bSeq u₀,
        Tendsto (fun m : ℕ ↦ rolloutLoss T
          (multiStepImexNeuralRollout D a d p (fisherReaction ρ) G dx dt 1 bSeq H m u₀)
          (imexReferenceTrajectory D a d p (fisherReaction ρ) G dx dt 1 bSeq u₀))
          atTop (nhds 0) ∧
        Tendsto (fun m : ℕ ↦ rolloutMSELoss T
          (multiStepImexNeuralRollout D a d p (fisherReaction ρ) G dx dt 1 bSeq H m u₀)
          (imexReferenceTrajectory D a d p (fisherReaction ρ) G dx dt 1 bSeq u₀))
          atTop (nhds 0)) :=
  fisherKolmogorov3D_imex_witness (by decide : 3 ≤ 129) hpw hpg hκg hρ hdx ⟨zero_lt_one, le_rfl⟩

end Fisher3DGrid

end Papers.arxiv_2109_01467
