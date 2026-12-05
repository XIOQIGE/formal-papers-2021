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

public import PaperLib.NumericalAnalysis.TimeIntegration.ExplicitHeun
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Matrix.Normed

/-!
# Continuous-Time Linear IVP Flow and Runge–Kutta Step Matrices

Formalization of Section 2 (`\eqref{eq:IVP}`–`\eqref{eq:IC}`) and the linear Runge–Kutta
stage and step-matrix formulation of Section 2.1
(`\eqref{eq:RKmethod}`–`\eqref{eq:discretizationRungeKutta}` and Assumption 2.3
*Identification of linear time-invariant systems with Dynamic Mode Decomposition*
(`arXiv:2109.06765`, `HeiU21-ArXiv.tex`), stated directly on the
canonical `ButcherTableau` carrier from `PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta`.

## Main declarations

- `Papers.arxiv_2109_06765.linearFlow`, `Papers.arxiv_2109_06765.linearFlow_def`,
  `Papers.arxiv_2109_06765.linearFlow_zero`, `Papers.arxiv_2109_06765.linearFlow_add`,
  `Papers.arxiv_2109_06765.linearFlow_nat_mul`,
  `Papers.arxiv_2109_06765.hasDerivAt_linearFlow`: continuous-time linear IVP solution
  $\exp(t F) x_0$ and its ODE verification.
- `Papers.arxiv_2109_06765.rkStageMatrix`, `Papers.arxiv_2109_06765.IsSuitableStepsize`,
  `Papers.arxiv_2109_06765.exists_pos_isSuitableStepsize`,
  `Papers.arxiv_2109_06765.rkWeightKronecker`, `Papers.arxiv_2109_06765.rkOnesKronecker`,
  `Papers.arxiv_2109_06765.rkStepMatrix`, `Papers.arxiv_2109_06765.IsRKInternalStages`,
  `Papers.arxiv_2109_06765.existsUnique_isRKInternalStages`,
  `Papers.arxiv_2109_06765.rkStepMatrix_mulVec_eq_of_isRKInternalStages`,
  `Papers.arxiv_2109_06765.isRKInternalStages_of_isStageSolution`,
  `Papers.arxiv_2109_06765.stageOut_eq_rkStepMatrix_mulVec_of_isStageSolution`,
  `Papers.arxiv_2109_06765.explicitStep_eq_rkStepMatrix_mulVec`: linear Runge–Kutta Kronecker
  stage system, step matrix $A_h$, and compatibility with `ButcherTableau.IsStageSolution`,
  `ButcherTableau.stageOut`, and `ButcherTableau.explicitStep`.

## Source correspondence

- `HeiU21-ArXiv.tex`:
  - Section 2 (`\eqref{eq:IVP}`–`\eqref{eq:IC}`, lines 228–241): `linearFlow`, `linearFlow_zero`,
    `linearFlow_add`, `linearFlow_nat_mul`, `hasDerivAt_linearFlow`.
  - Section 2.1 (`\eqref{eq:RKmethod}`–`\eqref{eq:discretizationRungeKutta}`, Assumption 2.3
    ``, lines 252–320): `rkStageMatrix`, `IsSuitableStepsize`,
    `exists_pos_isSuitableStepsize`, `rkWeightKronecker`, `rkOnesKronecker`, `rkStepMatrix`,
    `IsRKInternalStages`, `existsUnique_isRKInternalStages`,
    `rkStepMatrix_mulVec_eq_of_isRKInternalStages`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2109_06765

open scoped Matrix Kronecker

/-! ### 1. Continuous-Time Linear Initial Value Problem -/

section LinearFlow

/-- Solution `x(t; x₀) = exp(t F) x₀` of the continuous-time linear IVP `x'(t) = F x(t)`,
`x(0) = x₀`. -/
noncomputable def linearFlow {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) (t : ℝ)
    (x₀ : Fin n → ℝ) : Fin n → ℝ :=
  NormedSpace.exp (t • F) *ᵥ x₀

/-- Definitional unfolding of `linearFlow`. -/
theorem linearFlow_def {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (x₀ : Fin n → ℝ) :
    linearFlow F t x₀ = NormedSpace.exp (t • F) *ᵥ x₀ := rfl

/-- At `t = 0`, `linearFlow F 0 x₀` equals the initial state `x₀`. -/
@[simp, grind =]
theorem linearFlow_zero {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) (x₀ : Fin n → ℝ) :
    linearFlow F 0 x₀ = x₀ := by
  simp [linearFlow_def, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]

private lemma exp_smul_add {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ) :
    NormedSpace.exp ((s + t) • F) = NormedSpace.exp (s • F) * NormedSpace.exp (t • F) := by
  rw [add_smul]
  exact Matrix.exp_add_of_commute (s • F) (t • F) (((Commute.refl F).smul_left s).smul_right t)

/-- Semigroup flow property `linearFlow F (s + t) x₀ = linearFlow F s (linearFlow F t x₀)`. -/
theorem linearFlow_add {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ) (x₀ : Fin n → ℝ) :
    linearFlow F (s + t) x₀ = linearFlow F s (linearFlow F t x₀) := by
  rw [linearFlow_def, linearFlow_def, linearFlow_def, exp_smul_add, Matrix.mulVec_mulVec]

/-- Discrete-time sampling of `linearFlow` at integer multiples `i * h` equals multiplication by
`(exp(h F)) ^ i`. -/
theorem linearFlow_nat_mul {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) (i : ℕ) (h : ℝ)
    (x₀ : Fin n → ℝ) :
    linearFlow F ((i : ℝ) * h) x₀ = (NormedSpace.exp (h • F)) ^ i *ᵥ x₀ := by
  rw [linearFlow_def, mul_smul, Nat.cast_smul_eq_nsmul ℝ i (h • F), Matrix.exp_nsmul]

/-- The curve `t ↦ linearFlow F t x₀` satisfies the linear ODE `x'(t) = F x(t)`. -/
theorem hasDerivAt_linearFlow {n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (x₀ : Fin n → ℝ) :
    HasDerivAt (fun s ↦ linearFlow F s x₀) (F *ᵥ linearFlow F t x₀) t := by
  open scoped Matrix.Norms.Operator in
  have hA : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • F)) (F * NormedSpace.exp (t • F)) t :=
    hasDerivAt_exp_smul_const' F t
  let ev : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) :=
    { toLinearMap :=
        { toFun := fun M ↦ M *ᵥ x₀
          map_add' := fun M N ↦ Matrix.add_mulVec M N x₀
          map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec] }
      cont := continuous_pi fun i ↦ by
        simp only [Matrix.mulVec, dotProduct]
        fun_prop }
  have hderiv : HasDerivAt (fun s : ℝ ↦ ev (NormedSpace.exp (s • F)))
      (ev (F * NormedSpace.exp (t • F))) t :=
    ev.hasFDerivAt.comp_hasDerivAt t hA
  simpa [ev, linearFlow_def, Matrix.mulVec_mulVec] using hderiv

end LinearFlow

/-! ### 2. Linear Runge–Kutta Stage System and Step Matrix -/

section RKDefinitions

/-- The Kronecker stage system matrix `I_s ⊗ I_n - h (T.matrix ⊗ F)` of size `(s n) × (s n)`. -/
def rkStageMatrix {s n : ℕ} (T : ButcherTableau s) (F : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) :
    Matrix (Fin s × Fin n) (Fin s × Fin n) ℝ :=
  (1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) - h • (T.matrix ⊗ₖ F)

/-- Definitional unfolding of `rkStageMatrix`. -/
theorem rkStageMatrix_def {s n : ℕ} (T : ButcherTableau s) (F : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) :
    rkStageMatrix T F h =
      (1 : Matrix (Fin s) (Fin s) ℝ) ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) - h • (T.matrix ⊗ₖ F) :=
  rfl

/-- `rkStageMatrix T F h` simplifies to `1 - h • (T.matrix ⊗ₖ F)`. -/
theorem rkStageMatrix_eq_one_sub {s n : ℕ} (T : ButcherTableau s) (F : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) : rkStageMatrix T F h = 1 - h • (T.matrix ⊗ₖ F) := by
  rw [rkStageMatrix_def, Matrix.one_kronecker_one]

/-- Entrywise evaluation of `rkStageMatrix`. -/
@[simp, grind =]
theorem rkStageMatrix_apply {s n : ℕ} (T : ButcherTableau s) (F : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) (p q : Fin s × Fin n) :
    rkStageMatrix T F h p q =
      (if p = q then 1 else 0) - h * (T.matrix p.1 q.1 * F p.2 q.2) := by
  rw [rkStageMatrix_eq_one_sub]
  simp [Matrix.one_apply]

/-- At `h = 0`, `rkStageMatrix T F 0 = 1`. -/
@[simp, grind =]
theorem rkStageMatrix_zero {s n : ℕ} (T : ButcherTableau s) (F : Matrix (Fin n) (Fin n) ℝ) :
    rkStageMatrix T F 0 = 1 := by
  rw [rkStageMatrix_eq_one_sub, zero_smul, sub_zero]

/-- Step size `h` is suitable for `(T, F)` if `I_{sn} - h (T.matrix ⊗ F)` is invertible (`IsUnit`).
-/
def IsSuitableStepsize {s n : ℕ} (T : ButcherTableau s) (F : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) : Prop :=
  IsUnit (rkStageMatrix T F h)

/-- Definitional unfolding of `IsSuitableStepsize`. -/
theorem isSuitableStepsize_def {s n : ℕ} (T : ButcherTableau s) (F : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) : IsSuitableStepsize T F h = IsUnit (rkStageMatrix T F h) := rfl

/-- Characterization of `IsSuitableStepsize` as invertibility of `rkStageMatrix T F h`. -/
@[simp, grind =]
theorem isSuitableStepsize_iff {s n : ℕ} (T : ButcherTableau s) (F : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) : IsSuitableStepsize T F h ↔ IsUnit (rkStageMatrix T F h) := Iff.rfl

/-- Zero step size `h = 0` is always suitable. -/
theorem isSuitableStepsize_zero {s n : ℕ} (T : ButcherTableau s) (F : Matrix (Fin n) (Fin n) ℝ) :
    IsSuitableStepsize T F 0 := by
  rw [isSuitableStepsize_iff, rkStageMatrix_zero]
  exact isUnit_one

/-- For every Butcher tableau `T` and generator matrix `F`, there exists `h₀ > 0` such that every
`h ∈ (-h₀, h₀)` is a suitable step size (by continuity of the determinant at `h = 0`). -/
theorem exists_pos_isSuitableStepsize {s n : ℕ} (T : ButcherTableau s)
    (F : Matrix (Fin n) (Fin n) ℝ) :
    ∃ h₀ > 0, ∀ h ∈ Set.Ioo (-h₀) h₀, IsSuitableStepsize T F h := by
  have hcont_mat : Continuous fun h : ℝ ↦ rkStageMatrix T F h := by
    refine continuous_matrix fun p q ↦ ?_
    simp_rw [rkStageMatrix_apply]
    fun_prop
  have hdet0 : (rkStageMatrix T F 0).det ≠ 0 := by simp [rkStageMatrix_zero]
  have hnhds : {h : ℝ | (rkStageMatrix T F h).det ≠ 0} ∈ nhds (0 : ℝ) :=
    hcont_mat.matrix_det.continuousAt.preimage_mem_nhds (isOpen_ne.mem_nhds hdet0)
  obtain ⟨h₀, hh₀_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  refine ⟨h₀, hh₀_pos, fun h hh ↦ ?_⟩
  have hne : (rkStageMatrix T F h).det ≠ 0 :=
    hball (by simpa [Metric.mem_ball, Real.dist_eq, abs_lt] using hh)
  rw [isSuitableStepsize_iff, Matrix.isUnit_iff_isUnit_det]
  exact Ne.isUnit hne

/-- The `n × (s n)` weight Kronecker matrix `b^T ⊗ I_n`. -/
def rkWeightKronecker {s n : ℕ} (T : ButcherTableau s) : Matrix (Fin n) (Fin s × Fin n) ℝ :=
  Matrix.of fun i p ↦ if i = p.2 then T.weights p.1 else 0

/-- Definitional unfolding of `rkWeightKronecker`. -/
theorem rkWeightKronecker_def {s n : ℕ} (T : ButcherTableau s) :
    (rkWeightKronecker T : Matrix (Fin n) (Fin s × Fin n) ℝ) =
      Matrix.of fun i p ↦ if i = p.2 then T.weights p.1 else 0 := rfl

/-- Entrywise evaluation of `rkWeightKronecker`. -/
@[simp, grind =]
theorem rkWeightKronecker_apply {s n : ℕ} (T : ButcherTableau s) (i : Fin n) (p : Fin s × Fin n) :
    rkWeightKronecker T i p = if i = p.2 then T.weights p.1 else 0 := rfl

/-- The `(s n) × n` Kronecker block matrix `e ⊗ F`, where `e = (1, …, 1)^T ∈ ℝ^s`. -/
def rkOnesKronecker {s n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin s × Fin n) (Fin n) ℝ :=
  Matrix.of fun p k ↦ F p.2 k

/-- Definitional unfolding of `rkOnesKronecker`. -/
theorem rkOnesKronecker_def {s n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) :
    (rkOnesKronecker F : Matrix (Fin s × Fin n) (Fin n) ℝ) = Matrix.of fun p k ↦ F p.2 k := rfl

/-- Entrywise evaluation of `rkOnesKronecker`. -/
@[simp, grind =]
theorem rkOnesKronecker_apply {s n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) (p : Fin s × Fin n)
    (k : Fin n) : rkOnesKronecker F p k = F p.2 k := rfl

/-- The discrete-time Runge–Kutta step matrix
`A_h = I_n + h (b^T ⊗ I_n) (I_s ⊗ I_n - h (A ⊗ F))⁻¹ (e ⊗ F)`. -/
noncomputable def rkStepMatrix {s n : ℕ} (T : ButcherTableau s) (F : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + h • (rkWeightKronecker T * (rkStageMatrix T F h)⁻¹ * rkOnesKronecker F)

/-- Definitional unfolding of `rkStepMatrix`. -/
theorem rkStepMatrix_def {s n : ℕ} (T : ButcherTableau s) (F : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) :
    rkStepMatrix T F h =
      1 + h • (rkWeightKronecker T * (rkStageMatrix T F h)⁻¹ * rkOnesKronecker F) := rfl

/-- At `h = 0`, `rkStepMatrix T F 0 = 1`. -/
@[simp, grind =]
theorem rkStepMatrix_zero {s n : ℕ} (T : ButcherTableau s) (F : Matrix (Fin n) (Fin n) ℝ) :
    rkStepMatrix T F 0 = 1 := by
  rw [rkStepMatrix_def, zero_smul, add_zero]

/-- Internal stage equations `k_j = F x + h ∑_l a_{jl} F k_l` (`j : Fin s`) for a Butcher
tableau `T` on the linear system `F` with step size `h` at state `x`. -/
def IsRKInternalStages {s n : ℕ} (T : ButcherTableau s) (F : Matrix (Fin n) (Fin n) ℝ) (h : ℝ)
    (x : Fin n → ℝ) (k : Fin s → Fin n → ℝ) : Prop :=
  ∀ j : Fin s, k j = F *ᵥ x + h • ∑ l : Fin s, T.matrix j l • (F *ᵥ k l)

/-- Definitional unfolding of `IsRKInternalStages`. -/
theorem isRKInternalStages_def {s n : ℕ} (T : ButcherTableau s) (F : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) (x : Fin n → ℝ) (k : Fin s → Fin n → ℝ) :
    IsRKInternalStages T F h x k =
      ∀ j : Fin s, k j = F *ᵥ x + h • ∑ l : Fin s, T.matrix j l • (F *ᵥ k l) := rfl

/-- Componentwise characterization of `IsRKInternalStages`. -/
@[simp, grind =]
theorem isRKInternalStages_iff {s n : ℕ} (T : ButcherTableau s) (F : Matrix (Fin n) (Fin n) ℝ)
    (h : ℝ) (x : Fin n → ℝ) (k : Fin s → Fin n → ℝ) :
    IsRKInternalStages T F h x k ↔
      ∀ j : Fin s, k j = F *ᵥ x + h • ∑ l : Fin s, T.matrix j l • (F *ᵥ k l) := Iff.rfl

private lemma rkStageMatrix_mulVec_uncurry {s n : ℕ} (T : ButcherTableau s)
    (F : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (k : Fin s → Fin n → ℝ) (j : Fin s) (i : Fin n) :
    (rkStageMatrix T F h *ᵥ Function.uncurry k) (j, i) =
      k j i - h * ∑ l : Fin s, T.matrix j l * (F *ᵥ k l) i := by
  rw [rkStageMatrix_eq_one_sub, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.uncurry_apply_pair,
    Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Fintype.sum_prod_type]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  simp only [Finset.mul_sum, mul_assoc]

private lemma rkOnesKronecker_mulVec {s n : ℕ} (F : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ)
    (j : Fin s) (i : Fin n) :
    (rkOnesKronecker (s := s) F *ᵥ x) (j, i) = (F *ᵥ x) i := by
  simp [Matrix.mulVec, dotProduct, rkOnesKronecker_apply]

private lemma isRKInternalStages_iff_mulVec {s n : ℕ} (T : ButcherTableau s)
    (F : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (x : Fin n → ℝ) (k : Fin s → Fin n → ℝ) :
    IsRKInternalStages T F h x k ↔
      rkStageMatrix T F h *ᵥ Function.uncurry k = rkOnesKronecker F *ᵥ x := by
  rw [isRKInternalStages_iff]
  constructor
  · intro hk; ext ⟨j, i⟩
    rw [rkStageMatrix_mulVec_uncurry, rkOnesKronecker_mulVec]
    have hji := congr_fun (hk j) i
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul] at hji
    linarith
  · intro hmv j; ext i
    have hji := congr_fun hmv (j, i)
    rw [rkStageMatrix_mulVec_uncurry, rkOnesKronecker_mulVec] at hji
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    linarith

private lemma uncurry_eq_inv_mulVec {s n : ℕ} {T : ButcherTableau s} {F : Matrix (Fin n) (Fin n) ℝ}
    {h : ℝ} (hs : IsSuitableStepsize T F h) {x : Fin n → ℝ} {k : Fin s → Fin n → ℝ}
    (hmv : rkStageMatrix T F h *ᵥ Function.uncurry k = rkOnesKronecker F *ᵥ x) :
    Function.uncurry k = (rkStageMatrix T F h)⁻¹ *ᵥ (rkOnesKronecker F *ᵥ x) := by
  have hdet : IsUnit (rkStageMatrix T F h).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isSuitableStepsize_iff T F h).mp hs)
  calc Function.uncurry k
      = ((rkStageMatrix T F h)⁻¹ * rkStageMatrix T F h) *ᵥ Function.uncurry k := by
          rw [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
    _ = (rkStageMatrix T F h)⁻¹ *ᵥ (rkStageMatrix T F h *ᵥ Function.uncurry k) :=
          (Matrix.mulVec_mulVec _ _ _).symm
    _ = (rkStageMatrix T F h)⁻¹ *ᵥ (rkOnesKronecker F *ᵥ x) := by rw [hmv]

/-- Under `IsSuitableStepsize T F h`, the linear internal stage system has a unique solution
`k : Fin s → Fin n → ℝ`. -/
theorem existsUnique_isRKInternalStages {s n : ℕ} (T : ButcherTableau s)
    (F : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (hs : IsSuitableStepsize T F h) (x : Fin n → ℝ) :
    ∃! k : Fin s → Fin n → ℝ, IsRKInternalStages T F h x k := by
  have hdet : IsUnit (rkStageMatrix T F h).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp ((isSuitableStepsize_iff T F h).mp hs)
  refine ⟨fun j i ↦ ((rkStageMatrix T F h)⁻¹ *ᵥ (rkOnesKronecker F *ᵥ x)) (j, i), ?_, ?_⟩
  · dsimp only
    rw [isRKInternalStages_iff_mulVec]
    have hcur : Function.uncurry
        (fun j i ↦ ((rkStageMatrix T F h)⁻¹ *ᵥ (rkOnesKronecker F *ᵥ x)) (j, i)) =
        (rkStageMatrix T F h)⁻¹ *ᵥ (rkOnesKronecker F *ᵥ x) := by ext ⟨j, i⟩; rfl
    rw [hcur, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · intro k hk
    have hinv := uncurry_eq_inv_mulVec hs ((isRKInternalStages_iff_mulVec T F h x k).mp hk)
    ext j i
    exact congr_fun hinv (j, i)

private lemma rkWeightKronecker_mulVec_uncurry {s n : ℕ} (T : ButcherTableau s)
    (k : Fin s → Fin n → ℝ) :
    rkWeightKronecker T *ᵥ Function.uncurry k = ∑ j : Fin s, T.weights j • k j := by
  ext i
  simp only [Matrix.mulVec, dotProduct, rkWeightKronecker_apply, Function.uncurry_apply_pair,
    Fintype.sum_prod_type, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single i (fun m _ hm ↦ by simp [hm.symm])
    (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
  simp

/-- Under `IsSuitableStepsize T F h`, any internal stage solution `k` satisfies the matrix update
identity `x + h ∑ j, b_j k_j = rkStepMatrix T F h *ᵥ x`. -/
theorem rkStepMatrix_mulVec_eq_of_isRKInternalStages {s n : ℕ} (T : ButcherTableau s)
    (F : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (hs : IsSuitableStepsize T F h)
    {x : Fin n → ℝ} {k : Fin s → Fin n → ℝ} (hk : IsRKInternalStages T F h x k) :
    x + h • ∑ j : Fin s, T.weights j • k j = rkStepMatrix T F h *ᵥ x := by
  have hflat := uncurry_eq_inv_mulVec hs ((isRKInternalStages_iff_mulVec T F h x k).mp hk)
  rw [← rkWeightKronecker_mulVec_uncurry, hflat, rkStepMatrix_def, Matrix.add_mulVec,
    Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

/-- Applying `F *ᵥ ·` to any stage-value solution `Y` of `T.IsStageSolution (F *ᵥ ·) h x Y`
produces an internal stage derivative solution `k j = F *ᵥ Y j` solving `IsRKInternalStages`. -/
theorem isRKInternalStages_of_isStageSolution {s n : ℕ} {T : ButcherTableau s}
    {F : Matrix (Fin n) (Fin n) ℝ} {h : ℝ} {x : Fin n → ℝ} {Y : Fin s → Fin n → ℝ}
    (hY : T.IsStageSolution (F *ᵥ ·) h x Y) :
    IsRKInternalStages T F h x (fun j ↦ F *ᵥ Y j) := by
  rw [isRKInternalStages_iff]
  intro j
  have hj := (ButcherTableau.isStageSolution_iff_forall.mp hY j).symm
  change F.mulVecLin (Y j) =
    F.mulVecLin x + h • ∑ l : Fin s, T.matrix j l • F.mulVecLin (F.mulVecLin (Y l))
  conv_lhs => rw [hj]
  rw [map_add, map_smul, map_sum]
  congr 2
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [map_smul]
  simp_rw [Matrix.mulVecLin_apply]

/-- Under `IsSuitableStepsize T F h`, the stage readout `T.stageOut (F *ᵥ ·) h x Y` of any
Butcher stage-value solution equals `rkStepMatrix T F h *ᵥ x`. -/
theorem stageOut_eq_rkStepMatrix_mulVec_of_isStageSolution {s n : ℕ} {T : ButcherTableau s}
    {F : Matrix (Fin n) (Fin n) ℝ} {h : ℝ} (hs : IsSuitableStepsize T F h) {x : Fin n → ℝ}
    {Y : Fin s → Fin n → ℝ} (hY : T.IsStageSolution (F *ᵥ ·) h x Y) :
    T.stageOut (F *ᵥ ·) h x Y = rkStepMatrix T F h *ᵥ x := by
  simpa only [ButcherTableau.stageOut_apply] using
    rkStepMatrix_mulVec_eq_of_isRKInternalStages T F h hs
      (isRKInternalStages_of_isStageSolution hY)

/-- For any explicit Butcher tableau `T` at a suitable step size `h`, the canonical explicit
Runge–Kutta step `T.explicitStep (F *ᵥ ·) h x` agrees with `rkStepMatrix T F h *ᵥ x`. -/
theorem explicitStep_eq_rkStepMatrix_mulVec {s n : ℕ} {T : ButcherTableau s} (hT : T.IsExplicit)
    (F : Matrix (Fin n) (Fin n) ℝ) (h : ℝ) (hs : IsSuitableStepsize T F h) (x : Fin n → ℝ) :
    T.explicitStep (F *ᵥ ·) h x = rkStepMatrix T F h *ᵥ x :=
  stageOut_eq_rkStepMatrix_mulVec_of_isStageSolution hs
    (T.isStageSolution_explicitStages hT (F *ᵥ ·) h x)

end RKDefinitions

end Papers.arxiv_2109_06765
