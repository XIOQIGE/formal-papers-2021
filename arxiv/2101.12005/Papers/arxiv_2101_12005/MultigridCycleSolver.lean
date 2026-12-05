module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adem Kaya, "Multigrid as an exact solver",
   arXiv:2101.12005 (v1), https://arxiv.org/abs/2101.12005. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import «Papers».arxiv_2101_12005.ExactSolverAndMultigrid
public import «Papers».arxiv_2101_12005.OscillatorySmootherComparison

/-!
# Recursive Affine Multigrid Cycle Solver and Joint Non-Vacuity Witnesses

Formalizes the recursive affine multigrid cycle solver (`gamma`-cycle) and the joint unconditional
non-vacuity witness for `arXiv:2101.12005v1` (`manuscript.tex`,
`manuscript.tex:528-531`) under standard Lean axioms:

1. **Affine Weighted-Jacobi Update**:
   - Single-step and multi-step matrix updates `matWeightedJacobiUpdate`,
     `matWeightedJacobiUpdate_def`, `matWeightedJacobiMultiUpdate`,
     `matWeightedJacobiMultiUpdate_def`, `matWeightedJacobiMultiUpdate_nil`,
     `matWeightedJacobiMultiUpdate_cons`, and scaling invariance laws
     `matWeightedJacobiUpdate_smul`, `matWeightedJacobiMultiUpdate_smul`.
2. **Recursive Dyadic Multigrid Cycle (`dyadicMGUpdate`)**:
   - Recursive solver definition and unfolding/scaling lemmas `dyadicMGUpdate`,
     `dyadicMGUpdate_zero`, `dyadicMGUpdate_succ`, `dyadicMGUpdate_smul`.
   - Exactness of two W-cycle iterations (`gamma = 2`) with weights `(1, 1 / 2)`:
     `sub_dyadicMGUpdate_wCycle`, `dyadicMGUpdate_wCycle_exact_weights_two_iter`.
   - Non-nilpotency of the 3-grid V-cycle (`gamma = 1`, `L = 2`, `n = 9`):
     `sub_dyadicMGUpdate_threeGridVCycle`, `sub_dyadicMGUpdate_threeGridVCycle_exact_weights`,
     `dyadicMGUpdate_threeGridVCycle_exact_weights_ne_zero`.
3. **Joint Non-Vacuity Witness**:
   - `witness_exact_solver_and_multigrid` across `n = 5`, `n = 9`, and `n = 33`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2101_12005

/-- Single-step weighted-Jacobi affine update for an arbitrary square matrix `A`:
`x ↦ (I - ω D⁻¹ A) x + ω D⁻¹ f` where `D = A.diagPart`. -/
noncomputable def matWeightedJacobiUpdate {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (ω : ℝ) (f x : Fin m → ℝ) : Fin m → ℝ :=
  (1 - ω • (A.diagPart⁻¹ * A)) *ᵥ x + ω • (A.diagPart⁻¹ *ᵥ f)

/-- Definitional unfolding of `matWeightedJacobiUpdate`. -/
theorem matWeightedJacobiUpdate_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (ω : ℝ) (f x : Fin m → ℝ) :
    matWeightedJacobiUpdate A ω f x =
      (1 - ω • (A.diagPart⁻¹ * A)) *ᵥ x + ω • (A.diagPart⁻¹ *ᵥ f) := by rfl

/-- Multi-step weighted-Jacobi affine update for an arbitrary square matrix `A`, applying
weights `ω₁, …, ω_k` from right to left. -/
noncomputable def matWeightedJacobiMultiUpdate {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (ωs : List ℝ) (f x : Fin m → ℝ) : Fin m → ℝ :=
  ωs.foldr (fun ω y ↦ matWeightedJacobiUpdate A ω f y) x

/-- Definitional unfolding of `matWeightedJacobiMultiUpdate`. -/
theorem matWeightedJacobiMultiUpdate_def {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (ωs : List ℝ) (f x : Fin m → ℝ) :
    matWeightedJacobiMultiUpdate A ωs f x =
      ωs.foldr (fun ω y ↦ matWeightedJacobiUpdate A ω f y) x := by rfl

/-- Base case `ωs = []` of `matWeightedJacobiMultiUpdate`. -/
@[simp]
theorem matWeightedJacobiMultiUpdate_nil {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (f x : Fin m → ℝ) :
    matWeightedJacobiMultiUpdate A [] f x = x := by rfl

/-- Inductive step `ω :: ωs` of `matWeightedJacobiMultiUpdate`. -/
@[simp]
theorem matWeightedJacobiMultiUpdate_cons {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (ω : ℝ) (ωs : List ℝ) (f x : Fin m → ℝ) :
    matWeightedJacobiMultiUpdate A (ω :: ωs) f x =
      matWeightedJacobiUpdate A ω f (matWeightedJacobiMultiUpdate A ωs f x) := by rfl

private lemma diagPart_smul {m : ℕ} (c : ℝ) (A : Matrix (Fin m) (Fin m) ℝ) :
    (c • A).diagPart = c • A.diagPart := by
  ext i j
  rw [Matrix.smul_apply, Matrix.diagPart_def, Matrix.diagPart_def, Matrix.diagonal_apply,
    Matrix.diagonal_apply]
  split_ifs <;> simp

private lemma inv_smul_matrix {m : ℕ} {c : ℝ} (hc : c ≠ 0) (X : Matrix (Fin m) (Fin m) ℝ) :
    (c • X)⁻¹ = c⁻¹ • X⁻¹ := by
  by_cases hX : IsUnit X
  · refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_inv_cancel₀ hc,
      Matrix.mul_nonsing_inv X (X.isUnit_iff_isUnit_det.mp hX), one_smul]
  · have hnotX : ¬ IsUnit X.det := mt X.isUnit_iff_isUnit_det.mpr hX
    have hdet0 : X.det = 0 := by
      by_contra hne
      exact hnotX (Ne.isUnit hne)
    rw [Matrix.nonsing_inv_apply_not_isUnit X hnotX,
      Matrix.nonsing_inv_apply_not_isUnit (c • X)
        (by rw [Matrix.det_smul, hdet0, mul_zero]; exact not_isUnit_zero),
      smul_zero]

/-- Scaling invariance of single-step weighted-Jacobi: scaling the system matrix by `c ≠ 0`
scales the right-hand side by `c⁻¹`. -/
theorem matWeightedJacobiUpdate_smul {m : ℕ} {c : ℝ} (hc : c ≠ 0)
    (A : Matrix (Fin m) (Fin m) ℝ) (ω : ℝ) (f x : Fin m → ℝ) :
    matWeightedJacobiUpdate (c • A) ω f x =
      matWeightedJacobiUpdate A ω (c⁻¹ • f) x := by
  rw [matWeightedJacobiUpdate_def, matWeightedJacobiUpdate_def, diagPart_smul,
    inv_smul_matrix hc, smul_mul_smul_comm, inv_mul_cancel₀ hc, one_smul,
    Matrix.smul_mulVec, Matrix.mulVec_smul, smul_comm]

/-- Scaling invariance of multi-step weighted-Jacobi: scaling the system matrix by `c ≠ 0`
scales the right-hand side by `c⁻¹`. -/
theorem matWeightedJacobiMultiUpdate_smul {m : ℕ} {c : ℝ} (hc : c ≠ 0)
    (A : Matrix (Fin m) (Fin m) ℝ) (ωs : List ℝ) (f x : Fin m → ℝ) :
    matWeightedJacobiMultiUpdate (c • A) ωs f x =
      matWeightedJacobiMultiUpdate A ωs (c⁻¹ • f) x := by
  induction ωs with
  | nil => simp
  | cons ω ωs ih =>
    simp only [matWeightedJacobiMultiUpdate_cons]
    rw [ih, matWeightedJacobiUpdate_smul hc]

/-- Recursive affine multigrid cycle solver on a dyadic grid of level `L` (`2^{L+1} - 1`
interior unknowns) with cycle index `gamma` (`1` = V-cycle, `2` = W-cycle) and pre-smoothing
weights `ωs`. -/
noncomputable def dyadicMGUpdate (gamma : ℕ) :
    (L : ℕ) →
    Matrix (Fin (2 * dyadicCoarseDim L + 1)) (Fin (2 * dyadicCoarseDim L + 1)) ℝ →
    List ℝ →
    (Fin (2 * dyadicCoarseDim L + 1) → ℝ) →
    (Fin (2 * dyadicCoarseDim L + 1) → ℝ) →
    Fin (2 * dyadicCoarseDim L + 1) → ℝ
  | 0, A, ωs, f, x =>
    let xSmooth := matWeightedJacobiMultiUpdate A ωs f x
    let p₀ := dyadicCoarseDim 0
    xSmooth +
      prolongation1D p₀ *ᵥ
        ((Matrix.amgCoarseMatrix (restriction1D p₀) A (prolongation1D p₀))⁻¹ *ᵥ
          (restriction1D p₀ *ᵥ (f - A *ᵥ xSmooth)))
  | L + 1, A, ωs, f, x =>
    let p' := dyadicCoarseDim (L + 1)
    let e : Fin (2 * dyadicCoarseDim L + 1) ≃ Fin p' := finCongr (dyadicCoarseDim_succ L)
    let xSmooth := matWeightedJacobiMultiUpdate A ωs f x
    let rCoarse := restriction1D p' *ᵥ (f - A *ᵥ xSmooth)
    let ACoarse := Matrix.amgCoarseMatrix (restriction1D p') A (prolongation1D p')
    let eCoarseSub :=
      (dyadicMGUpdate gamma L (Matrix.reindex e.symm e.symm ACoarse) ωs
        (rCoarse ∘ e))^[gamma] 0
    xSmooth + prolongation1D p' *ᵥ (eCoarseSub ∘ e.symm)

/-- Definitional unfolding of `dyadicMGUpdate` at level `0`. -/
@[simp]
theorem dyadicMGUpdate_zero (gamma : ℕ)
    (A : Matrix (Fin (2 * dyadicCoarseDim 0 + 1)) (Fin (2 * dyadicCoarseDim 0 + 1)) ℝ)
    (ωs : List ℝ) (f x : Fin (2 * dyadicCoarseDim 0 + 1) → ℝ) :
    dyadicMGUpdate gamma 0 A ωs f x =
      let xSmooth := matWeightedJacobiMultiUpdate A ωs f x
      let p₀ := dyadicCoarseDim 0
      xSmooth +
        prolongation1D p₀ *ᵥ
          ((Matrix.amgCoarseMatrix (restriction1D p₀) A (prolongation1D p₀))⁻¹ *ᵥ
            (restriction1D p₀ *ᵥ (f - A *ᵥ xSmooth))) := by rfl

/-- Definitional unfolding of `dyadicMGUpdate` at level `L + 1`. -/
theorem dyadicMGUpdate_succ (gamma L : ℕ)
    (A : Matrix (Fin (2 * dyadicCoarseDim (L + 1) + 1))
      (Fin (2 * dyadicCoarseDim (L + 1) + 1)) ℝ)
    (ωs : List ℝ) (f x : Fin (2 * dyadicCoarseDim (L + 1) + 1) → ℝ) :
    dyadicMGUpdate gamma (L + 1) A ωs f x =
      let p' := dyadicCoarseDim (L + 1)
      let e : Fin (2 * dyadicCoarseDim L + 1) ≃ Fin p' := finCongr (dyadicCoarseDim_succ L)
      let xSmooth := matWeightedJacobiMultiUpdate A ωs f x
      let rCoarse := restriction1D p' *ᵥ (f - A *ᵥ xSmooth)
      let ACoarse := Matrix.amgCoarseMatrix (restriction1D p') A (prolongation1D p')
      let eCoarseSub :=
        (dyadicMGUpdate gamma L (Matrix.reindex e.symm e.symm ACoarse) ωs
          (rCoarse ∘ e))^[gamma] 0
      xSmooth + prolongation1D p' *ᵥ (eCoarseSub ∘ e.symm) := by rfl

private lemma amgCoarseMatrix_smul {m n : ℕ} (R_op : Matrix (Fin n) (Fin m) ℝ)
    (c : ℝ) (A : Matrix (Fin m) (Fin m) ℝ) (P : Matrix (Fin m) (Fin n) ℝ) :
    Matrix.amgCoarseMatrix R_op (c • A) P = c • Matrix.amgCoarseMatrix R_op A P := by
  rw [Matrix.amgCoarseMatrix_def, Matrix.amgCoarseMatrix_def, Matrix.mul_smul, Matrix.smul_mul]

/-- Scaling invariance of `dyadicMGUpdate`: scaling the system matrix by `c ≠ 0` scales the
right-hand side by `c⁻¹`. -/
theorem dyadicMGUpdate_smul (gamma : ℕ) :
    ∀ (L : ℕ) {c : ℝ} (_hc : c ≠ 0)
      (A : Matrix (Fin (2 * dyadicCoarseDim L + 1)) (Fin (2 * dyadicCoarseDim L + 1)) ℝ)
      (ωs : List ℝ) (f x : Fin (2 * dyadicCoarseDim L + 1) → ℝ),
      dyadicMGUpdate gamma L (c • A) ωs f x = dyadicMGUpdate gamma L A ωs (c⁻¹ • f) x
  | 0, c, hc, A, ωs, f, x => by
    simp only [dyadicMGUpdate_zero]
    rw [matWeightedJacobiMultiUpdate_smul hc, amgCoarseMatrix_smul, inv_smul_matrix hc]
    have hres :
        f - (c • A) *ᵥ matWeightedJacobiMultiUpdate A ωs (c⁻¹ • f) x =
          c • (c⁻¹ • f - A *ᵥ matWeightedJacobiMultiUpdate A ωs (c⁻¹ • f) x) := by
      rw [smul_sub, Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ hc, one_smul]
    rw [hres]
    simp only [Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ hc, one_smul]
  | L + 1, c, hc, A, ωs, f, x => by
    rw [dyadicMGUpdate_succ, dyadicMGUpdate_succ]
    dsimp only
    rw [matWeightedJacobiMultiUpdate_smul hc, amgCoarseMatrix_smul]
    have hres :
        f - (c • A) *ᵥ matWeightedJacobiMultiUpdate A ωs (c⁻¹ • f) x =
          c • (c⁻¹ • f - A *ᵥ matWeightedJacobiMultiUpdate A ωs (c⁻¹ • f) x) := by
      rw [smul_sub, Matrix.smul_mulVec, smul_smul, mul_inv_cancel₀ hc, one_smul]
    let e := finCongr (dyadicCoarseDim_succ L)
    let r0 := restriction1D (dyadicCoarseDim (L + 1)) *ᵥ
      (c⁻¹ • f - A *ᵥ matWeightedJacobiMultiUpdate A ωs (c⁻¹ • f) x)
    let A0 := Matrix.amgCoarseMatrix (restriction1D (dyadicCoarseDim (L + 1))) A
      (prolongation1D (dyadicCoarseDim (L + 1)))
    have hstep :
        dyadicMGUpdate gamma L (Matrix.reindex e.symm e.symm (c • A0)) ωs ((c • r0) ∘ e) =
          dyadicMGUpdate gamma L (Matrix.reindex e.symm e.symm A0) ωs (r0 ∘ e) := by
      funext y
      have hre : Matrix.reindex e.symm e.symm (c • A0) =
          c • Matrix.reindex e.symm e.symm A0 := by
        ext i j; simp
      have hcomp : (c • r0) ∘ e = c • (r0 ∘ e) := by ext i; rfl
      rw [hre, hcomp, dyadicMGUpdate_smul gamma L hc, smul_smul, inv_mul_cancel₀ hc, one_smul]
    change matWeightedJacobiMultiUpdate A ωs (c⁻¹ • f) x +
        prolongation1D (dyadicCoarseDim (L + 1)) *ᵥ
          ((dyadicMGUpdate gamma L (Matrix.reindex e.symm e.symm (c • A0)) ωs
            ((restriction1D (dyadicCoarseDim (L + 1)) *ᵥ
              (f - (c • A) *ᵥ matWeightedJacobiMultiUpdate A ωs (c⁻¹ • f) x)) ∘ e))^[gamma]
            0 ∘ e.symm) =
      matWeightedJacobiMultiUpdate A ωs (c⁻¹ • f) x +
        prolongation1D (dyadicCoarseDim (L + 1)) *ᵥ
          ((dyadicMGUpdate gamma L (Matrix.reindex e.symm e.symm A0) ωs (r0 ∘ e))^[gamma] 0 ∘
            e.symm)
    rw [hres, Matrix.mulVec_smul]
    change matWeightedJacobiMultiUpdate A ωs (c⁻¹ • f) x +
        prolongation1D (dyadicCoarseDim (L + 1)) *ᵥ
          ((dyadicMGUpdate gamma L (Matrix.reindex e.symm e.symm (c • A0)) ωs
            ((c • r0) ∘ e))^[gamma] 0 ∘ e.symm) = _
    rw [hstep]

private lemma sub_matWeightedJacobiUpdate_fineStiffness (p : ℕ) (ω : ℝ)
    (u x : Fin (2 * p + 1) → ℝ) :
    u - matWeightedJacobiUpdate (fineStiffness p) ω (fineStiffness p *ᵥ u) x =
      weightedJacobiStep p ω *ᵥ (u - x) := by
  rw [matWeightedJacobiUpdate_def, ← stiffnessDiag_def, ← weightedJacobiStep_def]
  have hfix :
      weightedJacobiStep p ω *ᵥ u + ω • ((stiffnessDiag p)⁻¹ *ᵥ (fineStiffness p *ᵥ u)) = u := by
    rw [weightedJacobiStep_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, sub_add_cancel]
  conv_lhs => arg 1; rw [← hfix]
  rw [add_sub_add_right_eq_sub, ← Matrix.mulVec_sub]

private lemma sub_matWeightedJacobiMultiUpdate_fineStiffness (p : ℕ) (ωs : List ℝ)
    (u x : Fin (2 * p + 1) → ℝ) :
    u - matWeightedJacobiMultiUpdate (fineStiffness p) ωs (fineStiffness p *ᵥ u) x =
      weightedJacobiSmoother p ωs *ᵥ (u - x) := by
  induction ωs with
  | nil => simp
  | cons ω ωs ih =>
    rw [matWeightedJacobiMultiUpdate_cons, sub_matWeightedJacobiUpdate_fineStiffness, ih,
      Matrix.mulVec_mulVec, weightedJacobiSmoother_cons]

private lemma reindex_coarseStiffness_dyadic (L : ℕ) :
    let p' := dyadicCoarseDim (L + 1)
    let e : Fin (2 * dyadicCoarseDim L + 1) ≃ Fin p' := finCongr (dyadicCoarseDim_succ L)
    Matrix.reindex e.symm e.symm (coarseStiffness p') =
      (2 : ℝ) • fineStiffness (dyadicCoarseDim L) := by
  intro p' e
  rw [coarseStiffness_eq_two_smul_dirichletLaplacian1D p']
  ext i j
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.smul_apply,
    smul_eq_mul, Matrix.dirichletLaplacian1D_apply, fineStiffness_apply,
    Matrix.poissonTridiag_apply]
  have hsp : coarseGridSpacing p' = gridSpacing (dyadicCoarseDim L) := by
    rw [coarseGridSpacing_def, gridSpacing_def, gridSpacing_def]
    have hp' : (p' : ℝ) = 2 * (dyadicCoarseDim L : ℝ) + 1 := by
      exact_mod_cast (dyadicCoarseDim_succ L).symm
    rw [hp']
    have hden : 2 * (dyadicCoarseDim L : ℝ) + 2 ≠ 0 := by positivity
    field_simp
    ring
  have hei : (e i).1 = i.1 := rfl
  have hej : (e j).1 = j.1 := rfl
  simp only [hsp, hei, hej]

private lemma reindex_mulVec_comp_symm {m n : ℕ} (e : Fin m ≃ Fin n)
    (M : Matrix (Fin m) (Fin m) ℝ) (v : Fin m → ℝ) :
    Matrix.reindex e e M *ᵥ (v ∘ e.symm) = (M *ᵥ v) ∘ e.symm := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Function.comp_apply]
  exact Equiv.sum_comp e.symm (fun k ↦ M (e.symm i) k * v k)

private lemma reindex_symm_mulVec_comp {m n : ℕ} (e : Fin m ≃ Fin n)
    (M : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    Matrix.reindex e.symm e.symm M *ᵥ (v ∘ e) = (M *ᵥ v) ∘ e := by
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_symm, Function.comp_apply]
  exact Equiv.sum_comp e (fun k ↦ M (e i) k * v k)

private noncomputable def dyadicMGMatrix (gamma : ℕ) :
    (L : ℕ) → List ℝ →
      Matrix (Fin (2 * dyadicCoarseDim L + 1)) (Fin (2 * dyadicCoarseDim L + 1)) ℝ
  | 0, ωs => twoGridMatrix (dyadicCoarseDim 0) ωs
  | L + 1, ωs =>
    let p' := dyadicCoarseDim (L + 1)
    let e : Fin (2 * dyadicCoarseDim L + 1) ≃ Fin p' := finCongr (dyadicCoarseDim_succ L)
    twoGridMatrix p' ωs +
      prolongation1D p' * Matrix.reindex e e (dyadicMGMatrix gamma L ωs ^ gamma) *
        (coarseStiffness p')⁻¹ * restriction1D p' * fineStiffness p' *
        weightedJacobiSmoother p' ωs

private lemma iterate_sub_of_step {α : Type*} [AddCommGroup α] [Module ℝ α]
    (step : α → α → α) (R : α →ₗ[ℝ] α)
    (hstep : ∀ u x : α, u - step u x = R (u - x)) :
    ∀ (k : ℕ) (u x : α), u - (step u)^[k] x = (R ^ k) (u - x)
  | 0, _, _ => by simp
  | k + 1, u, x => by
    rw [Function.iterate_succ_apply', hstep, iterate_sub_of_step step R hstep k, pow_succ']
    rfl

private lemma sub_dyadicMGUpdate_eq (gamma : ℕ) :
    ∀ (L : ℕ) (ωs : List ℝ) (u x : Fin (2 * dyadicCoarseDim L + 1) → ℝ),
      u - dyadicMGUpdate gamma L (fineStiffness (dyadicCoarseDim L)) ωs
          (fineStiffness (dyadicCoarseDim L) *ᵥ u) x =
        dyadicMGMatrix gamma L ωs *ᵥ (u - x)
  | 0, ωs, u, x => by
    rw [dyadicMGUpdate_zero]
    dsimp only
    let p₀ := dyadicCoarseDim 0
    let xSmooth := matWeightedJacobiMultiUpdate (fineStiffness p₀) ωs (fineStiffness p₀ *ᵥ u) x
    change u - (xSmooth + prolongation1D p₀ *ᵥ ((coarseStiffness p₀)⁻¹ *ᵥ
        (restriction1D p₀ *ᵥ (fineStiffness p₀ *ᵥ u - fineStiffness p₀ *ᵥ xSmooth)))) =
      twoGridMatrix p₀ ωs *ᵥ (u - x)
    have hres : fineStiffness p₀ *ᵥ u - fineStiffness p₀ *ᵥ xSmooth =
        fineStiffness p₀ *ᵥ (u - xSmooth) := (Matrix.mulVec_sub _ _ _).symm
    rw [hres, ← sub_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, coarseStiffness_def,
      ← Matrix.amgCoarseCorrection_def, Matrix.mulVec_mulVec]
    conv_lhs => arg 1; rw [← Matrix.one_mulVec (u - xSmooth)]
    rw [← Matrix.sub_mulVec, ← Matrix.amgErrorPropagation_def,
      sub_matWeightedJacobiMultiUpdate_fineStiffness, Matrix.mulVec_mulVec, ← twoGridMatrix_def]
  | L + 1, ωs, u, x => by
    rw [dyadicMGUpdate_succ]
    dsimp only
    let p' := dyadicCoarseDim (L + 1)
    let q := dyadicCoarseDim L
    let e : Fin (2 * q + 1) ≃ Fin p' := finCongr (dyadicCoarseDim_succ L)
    let xSmooth := matWeightedJacobiMultiUpdate (fineStiffness p') ωs (fineStiffness p' *ᵥ u) x
    let rCoarse := restriction1D p' *ᵥ (fineStiffness p' *ᵥ u - fineStiffness p' *ᵥ xSmooth)
    let w := (coarseStiffness p')⁻¹ *ᵥ rCoarse
    let u₀ : Fin (2 * q + 1) → ℝ := w ∘ e
    have hdet : IsUnit (coarseStiffness p').det :=
      (coarseStiffness p').isUnit_iff_isUnit_det.mp (isUnit_coarseStiffness p')
    have hcw : coarseStiffness p' *ᵥ w = rCoarse := by
      dsimp only [w]
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    have hBu₀ : (2 : ℝ) • (fineStiffness q *ᵥ u₀) = rCoarse ∘ e := by
      rw [← Matrix.smul_mulVec, ← reindex_coarseStiffness_dyadic L, reindex_symm_mulVec_comp, hcw]
    have hBu₀' : fineStiffness q *ᵥ u₀ = (2 : ℝ)⁻¹ • (rCoarse ∘ e) := by
      rw [← hBu₀, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    have hstep :
        dyadicMGUpdate gamma L (Matrix.reindex e.symm e.symm
            (Matrix.amgCoarseMatrix (restriction1D p') (fineStiffness p') (prolongation1D p')))
          ωs (rCoarse ∘ e) =
        dyadicMGUpdate gamma L (fineStiffness q) ωs (fineStiffness q *ᵥ u₀) := by
      funext y
      rw [← coarseStiffness_def, reindex_coarseStiffness_dyadic L,
        dyadicMGUpdate_smul gamma L two_ne_zero, hBu₀']
    have hiter := iterate_sub_of_step
      (fun u₁ y ↦ dyadicMGUpdate gamma L (fineStiffness q) ωs (fineStiffness q *ᵥ u₁) y)
      (dyadicMGMatrix gamma L ωs).mulVecLin
      (fun u₁ y ↦ sub_dyadicMGUpdate_eq gamma L ωs u₁ y) gamma u₀ 0
    rw [sub_zero] at hiter
    have hlinpow : ((dyadicMGMatrix gamma L ωs).mulVecLin ^ gamma) u₀ =
        (dyadicMGMatrix gamma L ωs ^ gamma) *ᵥ u₀ := by
      have hgen : ∀ (M : Matrix (Fin (2 * q + 1)) (Fin (2 * q + 1)) ℝ) (k : ℕ),
          (M.mulVecLin ^ k) u₀ = (M ^ k) *ᵥ u₀ := by
        intro M k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ', mul_apply_eq_comp, Matrix.mulVecLin_apply, ih, pow_succ',
            Matrix.mulVec_mulVec]
      exact hgen _ gamma
    rw [hlinpow] at hiter
    have heSub :
        (dyadicMGUpdate gamma L (Matrix.reindex e.symm e.symm
            (Matrix.amgCoarseMatrix (restriction1D p') (fineStiffness p') (prolongation1D p')))
          ωs (rCoarse ∘ e))^[gamma] 0 =
        u₀ - (dyadicMGMatrix gamma L ωs ^ gamma) *ᵥ u₀ := by
      rw [hstep, ← hiter, sub_sub_cancel]
    have heComp :
        ((dyadicMGUpdate gamma L (Matrix.reindex e.symm e.symm
            (Matrix.amgCoarseMatrix (restriction1D p') (fineStiffness p') (prolongation1D p')))
          ωs (rCoarse ∘ e))^[gamma] 0) ∘ e.symm =
        w - Matrix.reindex e e (dyadicMGMatrix gamma L ωs ^ gamma) *ᵥ w := by
      rw [heSub]
      have hu₀s : u₀ ∘ e.symm = w := by
        ext i; simp [u₀]
      have hre : ((dyadicMGMatrix gamma L ωs ^ gamma) *ᵥ u₀) ∘ e.symm =
          Matrix.reindex e e (dyadicMGMatrix gamma L ωs ^ gamma) *ᵥ w := by
        rw [← reindex_mulVec_comp_symm e (dyadicMGMatrix gamma L ωs ^ gamma) u₀, hu₀s]
      ext i
      simp only [Function.comp_apply, Pi.sub_apply]
      rw [← hre]
      simp [u₀]
    change u - (xSmooth + prolongation1D p' *ᵥ
        ((dyadicMGUpdate gamma L (Matrix.reindex e.symm e.symm
            (Matrix.amgCoarseMatrix (restriction1D p') (fineStiffness p') (prolongation1D p')))
          ωs (rCoarse ∘ e))^[gamma] 0 ∘ e.symm)) = _
    rw [heComp, Matrix.mulVec_sub, sub_add_eq_sub_sub, sub_sub_eq_add_sub, add_sub_right_comm]
    have htg : u - xSmooth - prolongation1D p' *ᵥ w = twoGridMatrix p' ωs *ᵥ (u - x) := by
      dsimp only [w, rCoarse]
      have hres : fineStiffness p' *ᵥ u - fineStiffness p' *ᵥ xSmooth =
          fineStiffness p' *ᵥ (u - xSmooth) := (Matrix.mulVec_sub _ _ _).symm
      rw [hres, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, coarseStiffness_def,
        ← Matrix.amgCoarseCorrection_def, Matrix.mulVec_mulVec]
      conv_lhs => arg 1; rw [← Matrix.one_mulVec (u - xSmooth)]
      rw [← Matrix.sub_mulVec, ← Matrix.amgErrorPropagation_def,
        sub_matWeightedJacobiMultiUpdate_fineStiffness, Matrix.mulVec_mulVec, ← twoGridMatrix_def]
    have hcorr :
        prolongation1D p' *ᵥ (Matrix.reindex e e (dyadicMGMatrix gamma L ωs ^ gamma) *ᵥ w) =
          (prolongation1D p' * Matrix.reindex e e (dyadicMGMatrix gamma L ωs ^ gamma) *
            (coarseStiffness p')⁻¹ * restriction1D p' * fineStiffness p' *
            weightedJacobiSmoother p' ωs) *ᵥ (u - x) := by
      dsimp only [w, rCoarse]
      have hres : fineStiffness p' *ᵥ u - fineStiffness p' *ᵥ xSmooth =
          fineStiffness p' *ᵥ (u - xSmooth) := (Matrix.mulVec_sub _ _ _).symm
      rw [hres, sub_matWeightedJacobiMultiUpdate_fineStiffness]
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rfl
    rw [htg, hcorr, ← Matrix.add_mulVec, dyadicMGMatrix]

private lemma dyadicMGMatrix_two_eq_wCycleMatrix (L : ℕ) (ωs : List ℝ) :
    dyadicMGMatrix 2 L ωs = wCycleMatrix L ωs := by
  induction L with
  | zero => simp [dyadicMGMatrix]
  | succ L ih =>
    rw [dyadicMGMatrix, wCycleMatrix_succ, ih]

/-- Single W-cycle (`gamma = 2`) error propagation: `u - x^{(1)} = R^W_L (u - x)`. -/
theorem sub_dyadicMGUpdate_wCycle (L : ℕ) (ωs : List ℝ)
    (u x : Fin (2 * dyadicCoarseDim L + 1) → ℝ) :
    u - dyadicMGUpdate 2 L (fineStiffness (dyadicCoarseDim L)) ωs
        (fineStiffness (dyadicCoarseDim L) *ᵥ u) x =
      wCycleMatrix L ωs *ᵥ (u - x) := by
  rw [sub_dyadicMGUpdate_eq, dyadicMGMatrix_two_eq_wCycleMatrix]

/-- Two iterations of the recursive dyadic W-cycle solver `dyadicMGUpdate 2 L` with weights
`(ω₁, ω₂) = (1, 1 / 2)` recover the exact discrete solution `(A^h)⁻¹ f` at every level `L`. -/
theorem dyadicMGUpdate_wCycle_exact_weights_two_iter (L : ℕ)
    (f x : Fin (2 * dyadicCoarseDim L + 1) → ℝ) :
    (dyadicMGUpdate 2 L (fineStiffness (dyadicCoarseDim L)) [1, 1 / 2] f)^[2] x =
      (fineStiffness (dyadicCoarseDim L))⁻¹ *ᵥ f := by
  let p := dyadicCoarseDim L
  let u := (fineStiffness p)⁻¹ *ᵥ f
  have hdet : IsUnit (fineStiffness p).det :=
    (fineStiffness p).isUnit_iff_isUnit_det.mp (posDef_fineStiffness p).isUnit
  have hAu : fineStiffness p *ᵥ u = f := by
    dsimp only [u]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  have hsub1 := sub_dyadicMGUpdate_wCycle L [1, 1 / 2] u x
  have hsub2 := sub_dyadicMGUpdate_wCycle L [1, 1 / 2] u
    (dyadicMGUpdate 2 L (fineStiffness p) [1, 1 / 2] f x)
  rw [hAu] at hsub1 hsub2
  have hiter :
      u - (dyadicMGUpdate 2 L (fineStiffness p) [1, 1 / 2] f)^[2] x =
        (wCycleMatrix L [1, 1 / 2] ^ 2) *ᵥ (u - x) := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hsub2, hsub1, Matrix.mulVec_mulVec,
      ← sq]
  rw [wCycleMatrix_exact_weights_sq_eq_zero L, Matrix.zero_mulVec, sub_eq_zero] at hiter
  exact hiter.symm

private lemma dyadicMGMatrix_one_two_eq_threeGridVCycleMatrix (ωs : List ℝ)
    (h0 : twoGridMatrix 0 ωs = 0) :
    dyadicMGMatrix 1 2 ωs = threeGridVCycleMatrix ωs := by
  have hm0 : dyadicMGMatrix 1 0 ωs = 0 := h0
  have hm1 : dyadicMGMatrix 1 1 ωs = twoGridMatrix 1 ωs := by
    have hdef : dyadicMGMatrix 1 1 ωs =
        twoGridMatrix (dyadicCoarseDim 1) ωs +
          prolongation1D (dyadicCoarseDim 1) *
            Matrix.reindex (finCongr (dyadicCoarseDim_succ 0))
              (finCongr (dyadicCoarseDim_succ 0)) (dyadicMGMatrix 1 0 ωs ^ 1) *
            (coarseStiffness (dyadicCoarseDim 1))⁻¹ *
            restriction1D (dyadicCoarseDim 1) * fineStiffness (dyadicCoarseDim 1) *
            weightedJacobiSmoother (dyadicCoarseDim 1) ωs := rfl
    rw [hdef, hm0, pow_one]
    have hre :
        Matrix.reindex (finCongr (dyadicCoarseDim_succ 0)) (finCongr (dyadicCoarseDim_succ 0))
          (0 : Matrix (Fin (2 * dyadicCoarseDim 0 + 1))
            (Fin (2 * dyadicCoarseDim 0 + 1)) ℝ) = 0 := by ext i j; simp
    rw [hre, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul,
      Matrix.zero_mul, add_zero]
    rfl
  have hdef2 : dyadicMGMatrix 1 2 ωs =
      twoGridMatrix (dyadicCoarseDim 2) ωs +
        prolongation1D (dyadicCoarseDim 2) *
          Matrix.reindex (finCongr (dyadicCoarseDim_succ 1))
            (finCongr (dyadicCoarseDim_succ 1)) (dyadicMGMatrix 1 1 ωs ^ 1) *
          (coarseStiffness (dyadicCoarseDim 2))⁻¹ *
          restriction1D (dyadicCoarseDim 2) * fineStiffness (dyadicCoarseDim 2) *
          weightedJacobiSmoother (dyadicCoarseDim 2) ωs := rfl
  rw [hdef2, pow_one, hm1]
  have hre : Matrix.reindex (finCongr (dyadicCoarseDim_succ 1)) (finCongr (dyadicCoarseDim_succ 1))
      (twoGridMatrix 1 ωs) = twoGridMatrix 1 ωs := by
    ext i j
    rfl
  rw [hre, threeGridVCycleMatrix_def]
  rfl

/-- Single 3-grid V-cycle (`gamma = 1`, `L = 2`, `n = 9`) error propagation whenever the
coarsest 3-point two-grid matrix vanishes (`twoGridMatrix 0 ωs = 0`, e.g. `ωs = [1, 1 / 2]`). -/
theorem sub_dyadicMGUpdate_threeGridVCycle (ωs : List ℝ) (h0 : twoGridMatrix 0 ωs = 0)
    (u x : Fin 7 → ℝ) :
    u - (by exact dyadicMGUpdate 1 2 (fineStiffness 3) ωs (fineStiffness 3 *ᵥ u) x : Fin 7 → ℝ) =
      threeGridVCycleMatrix ωs *ᵥ (u - x) := by
  have h := sub_dyadicMGUpdate_eq 1 2 ωs u x
  rw [dyadicMGMatrix_one_two_eq_threeGridVCycleMatrix ωs h0] at h
  exact h

/-- Single 3-grid V-cycle (`gamma = 1`, `L = 2`) error propagation for `(ω₁, ω₂) = (1, 1 / 2)`. -/
theorem sub_dyadicMGUpdate_threeGridVCycle_exact_weights (u x : Fin 7 → ℝ) :
    u - (by
        exact dyadicMGUpdate 1 2 (fineStiffness 3) [1, 1 / 2] (fineStiffness 3 *ᵥ u) x :
        Fin 7 → ℝ) =
      threeGridVCycleMatrix [1, 1 / 2] *ᵥ (u - x) :=
  sub_dyadicMGUpdate_threeGridVCycle [1, 1 / 2] twoGridMatrix_exact_weights_three u x

/-- On `n = 9`, iterating the recursive 3-grid V-cycle solver `dyadicMGUpdate 1 2` on the
homogeneous system `f = 0` from `![5, 2, 1, 0, 1, 2, 5]` never reaches `0`. -/
theorem dyadicMGUpdate_threeGridVCycle_exact_weights_ne_zero (m : ℕ) :
    (dyadicMGUpdate 1 2 (fineStiffness 3) [1, 1 / 2] 0)^[m]
      (![5, 2, 1, 0, 1, 2, 5] : Fin 7 → ℝ) ≠ 0 := by
  let v : Fin 7 → ℝ := ![5, 2, 1, 0, 1, 2, 5]
  let step : (Fin 7 → ℝ) → (Fin 7 → ℝ) :=
    dyadicMGUpdate 1 2 (fineStiffness 3) [1, 1 / 2] 0
  change step^[m] v ≠ 0
  have hstep : ∀ y : Fin 7 → ℝ,
      step y = threeGridVCycleMatrix [1, 1 / 2] *ᵥ y := by
    intro y
    let y' : Fin (2 * dyadicCoarseDim 2 + 1) → ℝ := y
    have hsub := sub_dyadicMGUpdate_eq 1 2 [1, 1 / 2] 0 y'
    rw [Matrix.mulVec_zero, zero_sub, zero_sub, Matrix.mulVec_neg, neg_inj] at hsub
    rw [dyadicMGMatrix_one_two_eq_threeGridVCycleMatrix [1, 1 / 2]
      twoGridMatrix_exact_weights_three] at hsub
    exact hsub
  have hiter : step^[m] v = ((1 / 16 : ℝ) ^ m) • v := by
    induction m with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply', ih, hstep, Matrix.mulVec_smul,
        threeGridVCycleMatrix_exact_weights_eig, smul_smul, ← pow_succ]
  intro hzero
  have h0 := congrFun hiter ⟨0, by omega⟩
  rw [hzero, Pi.zero_apply, Pi.smul_apply, smul_eq_mul] at h0
  have hv0 : v ⟨0, by omega⟩ = 5 := rfl
  rw [hv0] at h0
  have hpos : (0 : ℝ) < (1 / 16 : ℝ) ^ m * 5 := by positivity
  linarith

/-- Unconditional joint non-vacuity witness across `n = 5` (`p = 1`), `n = 9` (`p = 3`), and
`n = 33` (`p = 15`). -/
theorem witness_exact_solver_and_multigrid :
    (fineStiffness 1).PosDef ∧ (coarseStiffness 1).PosDef ∧
    (fineStiffness 3).PosDef ∧ (coarseStiffness 3).PosDef ∧
    (fineStiffness 15).PosDef ∧ (coarseStiffness 15).PosDef ∧
    twoGridMatrix 1 [1, 1 / 2] ≠ 0 ∧ twoGridMatrix 1 [1, 1 / 2] ^ 2 = 0 ∧
    wCycleMatrix 1 [1, 1 / 2] ≠ 0 ∧ wCycleMatrix 1 [1, 1 / 2] ^ 2 = 0 ∧
    wCycleMatrix 2 [1, 1 / 2] ≠ 0 ∧ wCycleMatrix 2 [1, 1 / 2] ^ 2 = 0 ∧
    (∀ (L : ℕ) (f x : Fin (2 * dyadicCoarseDim L + 1) → ℝ),
      (dyadicMGUpdate 2 L (fineStiffness (dyadicCoarseDim L)) [1, 1 / 2] f)^[2] x =
        (fineStiffness (dyadicCoarseDim L))⁻¹ *ᵥ f) ∧
    threeGridVCycleMatrix [1, 1 / 2] *ᵥ (![5, 2, 1, 0, 1, 2, 5] : Fin 7 → ℝ) =
      (1 / 16 : ℝ) • (![5, 2, 1, 0, 1, 2, 5] : Fin 7 → ℝ) ∧
    (∀ m : ℕ, threeGridVCycleMatrix [1, 1 / 2] ^ m ≠ 0) ∧
    (∀ m : ℕ,
      (dyadicMGUpdate 1 2 (fineStiffness 3) [1, 1 / 2] 0)^[m]
        (![5, 2, 1, 0, 1, 2, 5] : Fin 7 → ℝ) ≠ 0) ∧
    weightedJacobiSmootherEig 15 [1, 1 / 2] ⟨20, by omega⟩ ≠ 0 ∧
    ((0.12459 : ℝ) < |weightedJacobiSmootherEig 15 [1, 1 / 2] ⟨20, by omega⟩| ∧
      |weightedJacobiSmootherEig 15 [1, 1 / 2] ⟨20, by omega⟩| < 0.12460) ∧
    weightedJacobiSmootherEig 15 [2 / 3, 2 / 3] ⟨15, by omega⟩ = 1 / 9 ∧
    weightedJacobiSmootherEig 15 [1, 1 / 2] ⟨30, by omega⟩ < 0 := by
  obtain ⟨hk20_ne, _, hk20_bounds, ⟨_, hk15_val, _⟩, hk30_neg, _⟩ :=
    oscillatory_smoother_n33_comparison
  exact ⟨posDef_fineStiffness 1, posDef_coarseStiffness 1,
    posDef_fineStiffness 3, posDef_coarseStiffness 3,
    posDef_fineStiffness 15, posDef_coarseStiffness 15,
    twoGridMatrix_exact_weights_ne_zero_five, (twoGridMatrix_exact_weights_sq_eq_zero 1).2,
    wCycleMatrix_exact_weights_ne_zero 1 le_rfl, wCycleMatrix_exact_weights_sq_eq_zero 1,
    wCycleMatrix_exact_weights_ne_zero 2 (by omega), wCycleMatrix_exact_weights_sq_eq_zero 2,
    dyadicMGUpdate_wCycle_exact_weights_two_iter,
    threeGridVCycleMatrix_exact_weights_eig, threeGridVCycleMatrix_exact_weights_pow_ne_zero,
    dyadicMGUpdate_threeGridVCycle_exact_weights_ne_zero,
    hk20_ne, hk20_bounds, hk15_val, hk30_neg⟩

end Papers.arxiv_2101_12005
