module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Khosravi, Roy S. Smith,
   "Kernel-based Impulse Response Identification with Side-Information on Steady-State Gain",
   arXiv:2111.00409 (v2), https://arxiv.org/abs/2111.00409. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_00409.MainOptimization
public import Papers.arxiv_2111_00409.DiscreteTimeKernels
public import Papers.arxiv_2111_00409.DiscreteTimeRKHS

/-!
# Discrete-Time Gram Matrix Configuration, Joint Non-Vacuity, and Counterexample Witnesses

This module formalizes the discrete-time Gram matrix block decomposition in terms of the kernel
evaluation matrix `K`, the lower-triangular Toeplitz input matrix `T_u`, and the steady-state
representer `φ₀`, together with its full RKHS instantiation and closed-form `dcRepDT` norm
formulas for `kernelTCDT`, `kernelDCDT`, and `kernelSSDT`, from Section V-A of Mohammad Khosravi
and Roy S. Smith, *"Kernel-based Impulse Response
Identification with Side-Information on Steady-State Gain"* (`arXiv:2111.00409v2`), under standard
Lean axioms. It also establishes joint non-vacuity of `MainOptimization` and constructs explicit
genuine-carrier counterexample witnesses for Formalization Notes 1, 2, and 3 in `README.md`.

## Main declarations

* `Papers.arxiv_2111_00409.kernelMatrixDT`, `Papers.arxiv_2111_00409.toeplitzInputMatrixDT`,
  `Papers.arxiv_2111_00409.gramMatrixPhi_discreteTime_blocks`,
  `Papers.arxiv_2111_00409.gramMatrixPhi_discreteTime_blocks_rkhs`: discrete-time `K`, `T_u`,
  and the four-block Gram matrix decomposition.
* `Papers.arxiv_2111_00409.norm_dcRepDT_sq_kernelTCDT`, `norm_dcRepDT_sq_kernelDCDT`,
  `norm_dcRepDT_sq_kernelSSDT`: closed-form squared RKHS norms of `dcRepDT` on `ScalarRKHS`.
* `Papers.arxiv_2111_00409.gramMatrixPhi_tcHalf_unitImpulse`,
  `Papers.arxiv_2111_00409.linearIndependent_augBasis_tcHalf_unitImpulse`,
  `Papers.arxiv_2111_00409.jointNonVacuity_mainOptimization_tcHalf`: joint non-vacuity on
  `ScalarRKHS (kernelTCDT (1 / 2 : ℝ))`.
* `Papers.arxiv_2111_00409.not_existsUnique_isMinOn_infiniteDimObjective_huber_id`,
  `Papers.arxiv_2111_00409.printedEq35XStar_violates_constraint_tcHalf`,
  `Papers.arxiv_2111_00409.pseudoHuberLoss_neg_of_one_lt`: verified counterexample witnesses for
  Formalization Notes 1–3.

## Source correspondence

* `sec_05_SettingUpOptimization.tex`, Section V-A and
  `sec_99_Appendix.tex`, line 548: `kernelMatrixDT`,
  `toeplitzInputMatrixDT`, `gramMatrixPhi_discreteTime_blocks`,
  `gramMatrixPhi_discreteTime_blocks_rkhs`.
* `sec_04_MainOptimization.tex`, line 150 and lines 158–159: `pseudoHuberLoss_neg_of_one_lt`,
  `pseudoHuberLoss_two_zero`,
  `sigma_sub_sq_le_pseudoHuberLoss`.
* `sec_04_MainOptimization.tex`, lines 163–165 and 340–359, and
  `sec_99_Appendix.tex`, line 414:
  `not_existsUnique_isMinOn_infiniteDimObjective_huber_id`.
* `sec_04_MainOptimization.tex`, Corollary `\ref{cor:main_thm_SE}`, `\label{eqn:xstar}`
  (lines 396–403): `printedEq35XStar_violates_constraint_tcHalf`.

## Formalization notes

* **Note 1 (`sec_04_MainOptimization.tex`, lines 158–159)**:
  `pseudoHuberLoss σ e` has minimum `σ - σ²` at `e = 0`, which is negative for `σ > 1`
  (`pseudoHuberLoss 2 0 = -2`).
* **Note 2 (`sec_04_MainOptimization.tex`, lines 150, 163–165, and 340–359;
  `sec_99_Appendix.tex`, line 414)**: Under Huber loss (`σ = 1 / √5`) and `ρ = id`, both `0` and
  `φ 0 ≠ 0` minimize the objective.
* **Note 3 (`sec_04_MainOptimization.tex`, Corollary `\ref{cor:main_thm_SE}`,
  lines 396–403)**: The printed formula `printedEq35XStar` writes `Q a₀` instead of `Q⁻¹ a₀`; on
  `ScalarRKHS (kernelTCDT (1 / 2 : ℝ))`, `a₀ ⬝ᵥ x = 116 ≠ 1`.
-/

public section

namespace Papers.arxiv_2111_00409

open scoped InnerProductSpace RealInnerProductSpace BigOperators Matrix

/-! ### Section 1: Discrete-Time Gram Matrix Configuration (`thm:Phi_DT`) -/

section GramMatrixConfigurationDT

/-- The `n_D × n_D` discrete-time kernel evaluation matrix `K_{i,j} = k(i, j)`. -/
def kernelMatrixDT (k : ℕ → ℕ → ℝ) (nD : ℕ) : Matrix (Fin nD) (Fin nD) ℝ :=
  Matrix.of fun i j ↦ k i.1 j.1

/-- Definitional expansion of `kernelMatrixDT`. -/
theorem kernelMatrixDT_def (k : ℕ → ℕ → ℝ) (nD : ℕ) :
    kernelMatrixDT k nD = Matrix.of fun i j ↦ k i.1 j.1 := by rfl

@[simp, grind =]
theorem kernelMatrixDT_apply (k : ℕ → ℕ → ℝ) (nD : ℕ) (i j : Fin nD) :
    kernelMatrixDT k nD i j = k i.1 j.1 := by rfl

/-- When the kernel `k : ℕ → ℕ → ℝ` is symmetric, `kernelMatrixDT k nD` is symmetric. -/
theorem isSymm_kernelMatrixDT {k : ℕ → ℕ → ℝ} (hk : ∀ s t : ℕ, k s t = k t s) (nD : ℕ) :
    (kernelMatrixDT k nD).IsSymm := by ext i j; simp [hk]

/-- The `n_D × n_D` lower-triangular Toeplitz input matrix `[T_u]_{(i,j)} = u_{i - j}` for a
discrete-time system initially at rest (`u_t = 0` for `t < 0`). -/
def toeplitzInputMatrixDT (u : ℕ → ℝ) (nD : ℕ) : Matrix (Fin nD) (Fin nD) ℝ :=
  Matrix.of fun i j ↦ if j.1 ≤ i.1 then u (i.1 - j.1) else 0

/-- Definitional expansion of `toeplitzInputMatrixDT`. -/
theorem toeplitzInputMatrixDT_def (u : ℕ → ℝ) (nD : ℕ) :
    toeplitzInputMatrixDT u nD =
      Matrix.of fun i j ↦ if j.1 ≤ i.1 then u (i.1 - j.1) else 0 := by rfl

@[simp, grind =]
theorem toeplitzInputMatrixDT_apply (u : ℕ → ℝ) (nD : ℕ) (i j : Fin nD) :
    toeplitzInputMatrixDT u nD i j = if j.1 ≤ i.1 then u (i.1 - j.1) else 0 := by rfl

/-- On and below the main diagonal (`j ≤ i`), `toeplitzInputMatrixDT u nD i j = u (i - j)`. -/
theorem toeplitzInputMatrixDT_apply_of_le (u : ℕ → ℝ) {nD : ℕ} {i j : Fin nD}
    (h : j.1 ≤ i.1) : toeplitzInputMatrixDT u nD i j = u (i.1 - j.1) := by simp [h]

/-- Above the main diagonal (`i < j`), `toeplitzInputMatrixDT u nD i j = 0`. -/
theorem toeplitzInputMatrixDT_apply_of_lt (u : ℕ → ℝ) {nD : ℕ} {i j : Fin nD}
    (h : i.1 < j.1) : toeplitzInputMatrixDT u nD i j = 0 := by simp [not_le.mpr h]

section AbstractGramBlocks

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Top-left `(0, 0)` entry of `gramMatrixPhi φ₀ φ`: `Φ_{0,0} = ‖φ₀‖²`. -/
theorem gramMatrixPhi_zero_zero {nD : ℕ} (φ₀ : H) (φ : Fin nD → H) :
    gramMatrixPhi φ₀ φ 0 0 = ‖φ₀‖ ^ 2 := by
  simp only [gramMatrixPhi_apply, augBasis_zero, real_inner_self_eq_norm_sq]

/-- Bottom-left `(i.succ, 0)` block of `gramMatrixPhi φ₀ φ`: `Φ_{i+1, 0} = (T_u φ)_{i}`. -/
theorem gramMatrixPhi_succ_zero_eq_toeplitz_mulVec {nD : ℕ}
    (kSec : ℕ → H) (φ₀ : H) (φ0Vec : ℕ → ℝ) (u : ℕ → ℝ) (φ : Fin nD → H)
    (hφ0 : ∀ s : ℕ, ⟪kSec s, φ₀⟫_ℝ = φ0Vec s)
    (hφ : ∀ i : Fin nD, φ i = ∑ s : Fin nD, toeplitzInputMatrixDT u nD i s • kSec s.1)
    (i : Fin nD) :
    gramMatrixPhi φ₀ φ i.succ 0 =
      (toeplitzInputMatrixDT u nD).mulVec (fun s : Fin nD ↦ φ0Vec s.1) i := by
  simp only [gramMatrixPhi_apply, augBasis_succ, augBasis_zero]
  rw [hφ i, sum_inner]
  simp only [real_inner_smul_left, hφ0, Matrix.mulVec, dotProduct]

/-- Top-right `(0, j.succ)` block of `gramMatrixPhi φ₀ φ`: `Φ_{0, j+1} = (φᵀ T_uᵀ)_{j}`. -/
theorem gramMatrixPhi_zero_succ_eq_vecMul_toeplitz_transpose {nD : ℕ}
    (kSec : ℕ → H) (φ₀ : H) (φ0Vec : ℕ → ℝ) (u : ℕ → ℝ) (φ : Fin nD → H)
    (hφ0 : ∀ s : ℕ, ⟪kSec s, φ₀⟫_ℝ = φ0Vec s)
    (hφ : ∀ j : Fin nD, φ j = ∑ t : Fin nD, toeplitzInputMatrixDT u nD j t • kSec t.1)
    (j : Fin nD) :
    gramMatrixPhi φ₀ φ 0 j.succ =
      (toeplitzInputMatrixDT u nD)ᵀ.vecMul (fun s : Fin nD ↦ φ0Vec s.1) j := by
  rw [Matrix.vecMul_transpose,
    ← gramMatrixPhi_succ_zero_eq_toeplitz_mulVec kSec φ₀ φ0Vec u φ hφ0 hφ j]
  simp only [gramMatrixPhi_apply, real_inner_comm]

/-- Bottom-right `(i.succ, j.succ)` block of `gramMatrixPhi φ₀ φ`:
`Φ_{i+1, j+1} = (T_u K T_uᵀ)_{i,j}`. -/
theorem gramMatrixPhi_succ_succ_eq_toeplitz_kernel_toeplitz {nD : ℕ}
    (k : ℕ → ℕ → ℝ) (kSec : ℕ → H) (φ₀ : H) (u : ℕ → ℝ) (φ : Fin nD → H)
    (hk : ∀ s t : ℕ, ⟪kSec s, kSec t⟫_ℝ = k s t)
    (hφ : ∀ i : Fin nD, φ i = ∑ s : Fin nD, toeplitzInputMatrixDT u nD i s • kSec s.1)
    (i j : Fin nD) :
    gramMatrixPhi φ₀ φ i.succ j.succ =
      (toeplitzInputMatrixDT u nD * kernelMatrixDT k nD *
        (toeplitzInputMatrixDT u nD)ᵀ) i j := by
  simp only [gramMatrixPhi_apply, augBasis_succ]
  rw [hφ i, hφ j, sum_inner]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, kernelMatrixDT_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [inner_sum]; refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [real_inner_smul_left, real_inner_smul_right, hk s.1 t.1]; ring

/-- Complete four-block characterization of `Φ = gramMatrixPhi φ₀ φ`. -/
theorem gramMatrixPhi_discreteTime_blocks {nD : ℕ}
    (k : ℕ → ℕ → ℝ) (kSec : ℕ → H) (φ₀ : H) (φ0Vec : ℕ → ℝ) (u : ℕ → ℝ) (φ : Fin nD → H)
    (hk : ∀ s t : ℕ, ⟪kSec s, kSec t⟫_ℝ = k s t)
    (hφ0 : ∀ s : ℕ, ⟪kSec s, φ₀⟫_ℝ = φ0Vec s)
    (hφ : ∀ i : Fin nD, φ i = ∑ s : Fin nD, toeplitzInputMatrixDT u nD i s • kSec s.1) :
    gramMatrixPhi φ₀ φ 0 0 = ‖φ₀‖ ^ 2 ∧
      (∀ i : Fin nD, gramMatrixPhi φ₀ φ i.succ 0 =
        (toeplitzInputMatrixDT u nD).mulVec (fun s : Fin nD ↦ φ0Vec s.1) i) ∧
      (∀ j : Fin nD, gramMatrixPhi φ₀ φ 0 j.succ =
        (toeplitzInputMatrixDT u nD)ᵀ.vecMul (fun s : Fin nD ↦ φ0Vec s.1) j) ∧
      (∀ i j : Fin nD, gramMatrixPhi φ₀ φ i.succ j.succ =
        (toeplitzInputMatrixDT u nD * kernelMatrixDT k nD *
          (toeplitzInputMatrixDT u nD)ᵀ) i j) :=
  ⟨gramMatrixPhi_zero_zero φ₀ φ,
    gramMatrixPhi_succ_zero_eq_toeplitz_mulVec kSec φ₀ φ0Vec u φ hφ0 hφ,
    gramMatrixPhi_zero_succ_eq_vecMul_toeplitz_transpose kSec φ₀ φ0Vec u φ hφ0 hφ,
    gramMatrixPhi_succ_succ_eq_toeplitz_kernel_toeplitz k kSec φ₀ u φ hk hφ⟩

end AbstractGramBlocks

private lemma inputConvRep_convOpDTAtRestCLM_eq_toeplitz_sum
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H ℕ ℝ] (u : ℤ → ℝ) (hu : ∀ τ < 0, u τ = 0) {nD : ℕ} (i : Fin nD) :
    inputConvRep (convOpDTAtRestCLM H u hu i.1) =
      ∑ s : Fin nD,
        toeplitzInputMatrixDT (fun t : ℕ ↦ u (t : ℤ)) nD i s • rkhsSection H s.1 := by
  rw [inputConvRep_convOpDTAtRestCLM]; simp only [toeplitzInputMatrixDT_apply]
  rw [Fin.sum_univ_eq_sum_range (fun s : ℕ ↦
    (if s ≤ i.1 then u ((i.1 - s : ℕ) : ℤ) else 0) • rkhsSection H s) nD]
  have hzero :
      ∑ s ∈ Finset.range nD, (if s ≤ i.1 then u ((i.1 - s : ℕ) : ℤ) else 0) • rkhsSection H s =
      ∑ s ∈ Finset.range nD, if s ≤ i.1 then u ((i.1 - s : ℕ) : ℤ) • rkhsSection H s else 0 :=
    Finset.sum_congr rfl fun s _ ↦ by split_ifs <;> simp
  have hfilt : (Finset.range nD).filter (· ≤ i.1) = Finset.range (i.1 + 1) := by
    ext s; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [hzero, ← Finset.sum_filter, hfilt]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))]

/-- RKHS-wired discrete-time Gram matrix block decomposition:
discharges `hk`, `hφ0`, and `hφ` automatically from `DiscreteTimeRKHS` for `dcRepDT hk` and
`convOpDTAtRestCLM`. -/
theorem gramMatrixPhi_discreteTime_blocks_rkhs
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [RKHS ℝ H ℕ ℝ] (hk : IsIntegrableKernelDT (rkhsScalarKernel H))
    (u : ℤ → ℝ) (hu : ∀ τ < 0, u τ = 0) (nD : ℕ) :
    gramMatrixPhi (dcRepDT hk)
        (fun i : Fin nD ↦ inputConvRep (convOpDTAtRestCLM H u hu i.1)) 0 0 = ‖dcRepDT hk‖ ^ 2 ∧
      (∀ i : Fin nD,
        gramMatrixPhi (dcRepDT hk)
            (fun j : Fin nD ↦ inputConvRep (convOpDTAtRestCLM H u hu j.1)) i.succ 0 =
          (toeplitzInputMatrixDT (fun t : ℕ ↦ u (t : ℤ)) nD).mulVec
            (fun s : Fin nD ↦ ⇑(dcRepDT hk) s.1) i) ∧
      (∀ j : Fin nD,
        gramMatrixPhi (dcRepDT hk)
            (fun i : Fin nD ↦ inputConvRep (convOpDTAtRestCLM H u hu i.1)) 0 j.succ =
          (toeplitzInputMatrixDT (fun t : ℕ ↦ u (t : ℤ)) nD)ᵀ.vecMul
            (fun s : Fin nD ↦ ⇑(dcRepDT hk) s.1) j) ∧
      (∀ i j : Fin nD,
        gramMatrixPhi (dcRepDT hk)
            (fun r : Fin nD ↦ inputConvRep (convOpDTAtRestCLM H u hu r.1)) i.succ j.succ =
          (toeplitzInputMatrixDT (fun t : ℕ ↦ u (t : ℤ)) nD *
            kernelMatrixDT (rkhsScalarKernel H) nD *
            (toeplitzInputMatrixDT (fun t : ℕ ↦ u (t : ℤ)) nD)ᵀ) i j) :=
  gramMatrixPhi_discreteTime_blocks (rkhsScalarKernel H) (rkhsSection H) (dcRepDT hk)
    (fun s ↦ ⇑(dcRepDT hk) s) (fun t : ℕ ↦ u (t : ℤ))
    (fun i : Fin nD ↦ inputConvRep (convOpDTAtRestCLM H u hu i.1))
    (fun s t ↦ by rw [inner_rkhsSection_rkhsSection, rkhsScalarKernel_symm])
    (fun s ↦ rkhsSection_inner s (dcRepDT hk))
    (fun i ↦ inputConvRep_convOpDTAtRestCLM_eq_toeplitz_sum u hu i)

/-- Transport of `IsIntegrableKernelDT` along `rkhsScalarKernel (ScalarRKHS k) = k`. -/
theorem isIntegrableKernelDT_rkhsScalarKernel_scalarRKHS (k : ℕ → ℕ → ℝ)
    [Fact (scalarKernelMatrix k).PosSemidef] (hk : IsIntegrableKernelDT k) :
    IsIntegrableKernelDT (rkhsScalarKernel (ScalarRKHS k)) := by
  rwa [show rkhsScalarKernel (ScalarRKHS k) = k from
    funext fun s ↦ funext fun t ↦ rkhsScalarKernel_scalarRKHS k s t]

/-- Pointwise evaluation of `dcRepDT` on `ScalarRKHS (kernelTCDT α)` equals `phiZeroTCDT α`. -/
theorem dcRepDT_apply_kernelTCDT {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    [Fact (scalarKernelMatrix (kernelTCDT α)).PosSemidef]
    (hk : IsIntegrableKernelDT (rkhsScalarKernel (ScalarRKHS (kernelTCDT α)))) (t : ℕ) :
    ⇑(dcRepDT hk) t = phiZeroTCDT α t := by
  rw [dcRepDT_apply hk t]; simp_rw [rkhsScalarKernel_scalarRKHS]
  exact tsum_kernelTCDT_eq_phiZeroTCDT hα0 hα1 t

/-- Squared RKHS norm of `dcRepDT` on `ScalarRKHS (kernelTCDT α)` equals `normPhiZeroTCDT α`. -/
theorem norm_dcRepDT_sq_kernelTCDT {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    [Fact (scalarKernelMatrix (kernelTCDT α)).PosSemidef]
    (hk : IsIntegrableKernelDT (rkhsScalarKernel (ScalarRKHS (kernelTCDT α)))) :
    ‖dcRepDT hk‖ ^ 2 = normPhiZeroTCDT α := by
  rw [(dcRepDT_norm_sq hk).2]; simp_rw [rkhsScalarKernel_scalarRKHS]
  exact tsum_tsum_kernelTCDT_eq_normPhiZeroTCDT hα0 hα1

/-- Pointwise evaluation of `dcRepDT` on `ScalarRKHS (kernelDCDT α γ)` equals
`phiZeroDCDT α γ` for all `|γ| < α ^ (-1/2)` (including `γ = 1`). -/
theorem dcRepDT_apply_kernelDCDT {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : |γ| < α ^ (-(1 / 2 : ℝ)))
    [Fact (scalarKernelMatrix (kernelDCDT α γ)).PosSemidef]
    (hk : IsIntegrableKernelDT (rkhsScalarKernel (ScalarRKHS (kernelDCDT α γ)))) (t : ℕ) :
    ⇑(dcRepDT hk) t = phiZeroDCDT α γ t := by
  rw [dcRepDT_apply hk t]; simp_rw [rkhsScalarKernel_scalarRKHS]
  exact tsum_kernelDCDT_eq_phiZeroDCDT hα0 hα1 hγ t

/-- Squared RKHS norm of `dcRepDT` on `ScalarRKHS (kernelDCDT α γ)` equals
`normPhiZeroDCDT α γ` for all `|γ| < α ^ (-1/2)` (including `γ = 1`). -/
theorem norm_dcRepDT_sq_kernelDCDT {α γ : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hγ : |γ| < α ^ (-(1 / 2 : ℝ)))
    [Fact (scalarKernelMatrix (kernelDCDT α γ)).PosSemidef]
    (hk : IsIntegrableKernelDT (rkhsScalarKernel (ScalarRKHS (kernelDCDT α γ)))) :
    ‖dcRepDT hk‖ ^ 2 = normPhiZeroDCDT α γ := by
  rw [(dcRepDT_norm_sq hk).2]; simp_rw [rkhsScalarKernel_scalarRKHS]
  exact tsum_tsum_kernelDCDT_eq_normPhiZeroDCDT hα0 hα1 hγ

/-- Pointwise evaluation of `dcRepDT` on `ScalarRKHS (kernelSSDT α)` equals `phiZeroSSDT α`. -/
theorem dcRepDT_apply_kernelSSDT {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    [Fact (scalarKernelMatrix (kernelSSDT α)).PosSemidef]
    (hk : IsIntegrableKernelDT (rkhsScalarKernel (ScalarRKHS (kernelSSDT α)))) (t : ℕ) :
    ⇑(dcRepDT hk) t = phiZeroSSDT α t := by
  rw [dcRepDT_apply hk t]; simp_rw [rkhsScalarKernel_scalarRKHS]
  exact tsum_kernelSSDT_eq_phiZeroSSDT hα0 hα1 t

/-- Squared RKHS norm of `dcRepDT` on `ScalarRKHS (kernelSSDT α)` equals `normPhiZeroSSDT α`. -/
theorem norm_dcRepDT_sq_kernelSSDT {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    [Fact (scalarKernelMatrix (kernelSSDT α)).PosSemidef]
    (hk : IsIntegrableKernelDT (rkhsScalarKernel (ScalarRKHS (kernelSSDT α)))) :
    ‖dcRepDT hk‖ ^ 2 = normPhiZeroSSDT α := by
  rw [(dcRepDT_norm_sq hk).2]; simp_rw [rkhsScalarKernel_scalarRKHS]
  exact tsum_tsum_kernelSSDT_eq_normPhiZeroSSDT hα0 hα1

end GramMatrixConfigurationDT

/-! ### Section 2: Joint Non-Vacuity Instantiation of `MainOptimization` -/

section JointNonVacuity

/-- Positive-semidefiniteness fact for the `1 / 2` Tuned/Correlated operator matrix. -/
theorem fact_posSemidef_tcHalf :
    Fact (scalarKernelMatrix (kernelTCDT (1 / 2 : ℝ))).PosSemidef :=
  ⟨posSemidef_scalarKernelMatrix (isMercerKernel_kernelTCDT (by norm_num) (by norm_num))⟩

namespace TCDTHalf
scoped instance instFactPosSemidefTCHalf :
    Fact (scalarKernelMatrix (kernelTCDT (1 / 2 : ℝ))).PosSemidef :=
  fact_posSemidef_tcHalf
end TCDTHalf

open scoped TCDTHalf

/-- Integrability of the reproducing kernel of `ScalarRKHS (kernelTCDT (1 / 2 : ℝ))`. -/
theorem integrable_rkhsScalarKernel_tcHalf :
    IsIntegrableKernelDT (rkhsScalarKernel (ScalarRKHS (kernelTCDT (1 / 2 : ℝ)))) :=
  isIntegrableKernelDT_rkhsScalarKernel_scalarRKHS (kernelTCDT (1 / 2 : ℝ))
    (isIntegrableKernelDT_kernelTCDT (by norm_num) (by norm_num))

private lemma normPhiZeroTCDT_half : normPhiZeroTCDT (1 / 2 : ℝ) = 6 := by
  rw [normPhiZeroTCDT_def]; norm_num

private lemma phiZeroTCDT_half_zero : phiZeroTCDT (1 / 2 : ℝ) 0 = 2 := by
  rw [phiZeroTCDT_def]; norm_num

private lemma phiZeroTCDT_half_one : phiZeroTCDT (1 / 2 : ℝ) 1 = 3 / 2 := by
  rw [phiZeroTCDT_def]; norm_num

/-- The unit impulse input signal `τ ↦ if τ = 0 then 1 else 0` is initially at rest. -/
theorem unitImpulse_atRest : ∀ τ : ℤ, τ < 0 → (if τ = 0 then (1 : ℝ) else 0) = 0 := fun τ hτ ↦ by
  simp [ne_of_lt hτ]

private lemma inputConvRep_unitImpulse_zero :
    inputConvRep (convOpDTAtRestCLM (ScalarRKHS (kernelTCDT (1 / 2 : ℝ)))
      (fun τ : ℤ ↦ if τ = 0 then (1 : ℝ) else 0) unitImpulse_atRest 0) =
      rkhsSection (ScalarRKHS (kernelTCDT (1 / 2 : ℝ))) 0 := by
  rw [inputConvRep_convOpDTAtRestCLM]; simp

private lemma linearIndependent_of_gram2x2 {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {φ₀ : H} {φ : Fin 1 → H}
    (hgram : gramMatrixPhi φ₀ φ = ![![6, 2], ![2, 1]]) :
    LinearIndependent ℝ (augBasis φ₀ φ) := by
  rw [Fintype.linearIndependent_iff]; intro c hc i
  have h1 : (1 : Fin 2) = Fin.succ 0 := rfl
  have h00 : ⟪φ₀, φ₀⟫_ℝ = 6 := by
    have h : gramMatrixPhi φ₀ φ 0 0 = 6 := congrFun (congrFun hgram 0) 0
    simpa only [gramMatrixPhi_apply, augBasis_zero] using h
  have h01 : ⟪φ₀, φ 0⟫_ℝ = 2 := by
    have h : gramMatrixPhi φ₀ φ 0 1 = 2 := congrFun (congrFun hgram 0) 1
    simpa only [h1, gramMatrixPhi_apply, augBasis_zero, augBasis_succ] using h
  have h10 : ⟪φ 0, φ₀⟫_ℝ = 2 := by rw [real_inner_comm, h01]
  have h11 : ⟪φ 0, φ 0⟫_ℝ = 1 := by
    have h : gramMatrixPhi φ₀ φ 1 1 = 1 := congrFun (congrFun hgram 1) 1
    simpa only [h1, gramMatrixPhi_apply, augBasis_succ] using h
  have hsum : c 0 • φ₀ + c 1 • φ 0 = 0 := by
    rwa [Fin.sum_univ_two, h1, augBasis_zero, augBasis_succ] at hc
  have heq0 : 6 * c 0 + 2 * c 1 = 0 := by
    have hi := congrArg (⟪φ₀, ·⟫_ℝ) hsum
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right, h00, h01] at hi; linarith
  have heq1 : 2 * c 0 + c 1 = 0 := by
    have hi := congrArg (⟪φ 0, ·⟫_ℝ) hsum
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right, h10, h11] at hi; linarith
  fin_cases i <;> dsimp <;> linarith

private lemma subMatrixA_of_gram2x2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ₀ : H} {φ : Fin 1 → H} (hgram : gramMatrixPhi φ₀ φ = ![![6, 2], ![2, 1]]) :
    subMatrixA φ₀ φ = ![![2, 1]] := by
  ext i j; fin_cases i; fin_cases j <;>
    exact (subMatrixA_eq_gramMatrixPhi_succ _ _ _ _).trans (congrFun (congrFun hgram 1) _)

private lemma firstColA0_of_gram2x2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ₀ : H} {φ : Fin 1 → H} (hgram : gramMatrixPhi φ₀ φ = ![![6, 2], ![2, 1]]) :
    firstColA0 φ₀ φ = ![6, 2] := by
  ext j; fin_cases j <;>
    exact (firstColA0_eq_gramMatrixPhi_zero _ _ _).trans (congrFun (congrFun hgram 0) _)

private lemma quadMatrixQ_of_gram2x2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ₀ : H} {φ : Fin 1 → H} (hgram : gramMatrixPhi φ₀ φ = ![![6, 2], ![2, 1]]) :
    quadMatrixQ φ₀ φ 1 = ![![10, 4], ![4, 2]] := by
  have hA : ∀ a b, subMatrixA φ₀ φ a b = ![![2, 1]] a b :=
    fun a b ↦ congrFun (congrFun (subMatrixA_of_gram2x2 hgram) a) b
  have hΦ : ∀ a b, gramMatrixPhi φ₀ φ a b = ![![6, 2], ![2, 1]] a b :=
    fun a b ↦ congrFun (congrFun hgram a) b
  rw [quadMatrixQ_def]; ext i j
  rw [Matrix.add_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, one_mul]
  simp_rw [Matrix.transpose_apply, hA, hΦ]; fin_cases i <;> fin_cases j <;> simp <;> norm_num

private lemma closedFormXStar_of_gram2x2 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {φ₀ : H} {φ : Fin 1 → H} (hgram : gramMatrixPhi φ₀ φ = ![![6, 2], ![2, 1]]) :
    closedFormXStar φ₀ φ ![0] 1 1 = ![1 / 4, -(1 / 4)] ∧
      closedFormGammaStar φ₀ φ ![0] 1 1 = -(1 / 4) := by
  have hQ : ∀ a b, quadMatrixQ φ₀ φ 1 a b = ![![10, 4], ![4, 2]] a b :=
    fun a b ↦ congrFun (congrFun (quadMatrixQ_of_gram2x2 hgram) a) b
  have ha0 : ∀ a, firstColA0 φ₀ φ a = ![6, 2] a :=
    fun a ↦ congrFun (firstColA0_of_gram2x2 hgram) a
  have hA : ∀ a b, subMatrixA φ₀ φ a b = ![![2, 1]] a b :=
    fun a b ↦ congrFun (congrFun (subMatrixA_of_gram2x2 hgram) a) b
  have hkkt : SatisfiesKKT φ₀ φ ![0] 1 1 ![1 / 4, -(1 / 4)] (-(1 / 4)) := by
    rw [satisfiesKKT_iff]; refine ⟨?_, ?_⟩
    · ext i
      rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, Matrix.mulVec, dotProduct,
        dotProduct]
      simp_rw [Matrix.transpose_apply, hQ, ha0, hA]
      fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num
    · rw [dotProduct]; simp_rw [ha0]; simp [Fin.sum_univ_two]; norm_num
  have heq := (satisfiesKKT_iff_eq_closedForm ![0] 1
    (linearIndependent_of_gram2x2 hgram) one_pos ![1 / 4, -(1 / 4)] (-(1 / 4))).mp hkkt
  exact ⟨heq.1.symm, heq.2.symm⟩

/-- Gram matrix `Φ = ![![6, 2], ![2, 1]]` for `ScalarRKHS (kernelTCDT (1 / 2 : ℝ))` with unit
impulse input `u = (1, 0, …)` at measurement instant `t₁ = 0`. -/
theorem gramMatrixPhi_tcHalf_unitImpulse :
    let H := ScalarRKHS (kernelTCDT (1 / 2 : ℝ))
    let φ₀ : H := dcRepDT integrable_rkhsScalarKernel_tcHalf
    let φ : Fin 1 → H := fun _ ↦ inputConvRep (convOpDTAtRestCLM H
      (fun τ : ℤ ↦ if τ = 0 then (1 : ℝ) else 0) unitImpulse_atRest 0)
    gramMatrixPhi φ₀ φ = ![![6, 2], ![2, 1]] := by
  intro H φ₀ φ
  have hk00 : ‖φ₀‖ ^ 2 = 6 := by
    rw [norm_dcRepDT_sq_kernelTCDT (by norm_num) (by norm_num), normPhiZeroTCDT_half]
  have hk01 : ⟪φ₀, rkhsSection H 0⟫_ℝ = 2 := by
    rw [inner_rkhsSection, dcRepDT_apply_kernelTCDT (by norm_num) (by norm_num),
      phiZeroTCDT_half_zero]
  have hk11 : ⟪rkhsSection H 0, rkhsSection H 0⟫_ℝ = 1 := by
    rw [inner_rkhsSection_rkhsSection, rkhsScalarKernel_scalarRKHS, kernelTCDT_self]; norm_num
  have h1 : (1 : Fin 2) = Fin.succ 0 := rfl
  ext i j; fin_cases i <;> fin_cases j <;> dsimp
  · simp only [augBasis_zero, real_inner_self_eq_norm_sq, hk00]
  · simp only [augBasis_zero, h1, augBasis_succ]
    dsimp only [φ]; rw [inputConvRep_unitImpulse_zero, hk01]
  · simp only [h1, augBasis_succ, augBasis_zero]
    dsimp only [φ]; rw [inputConvRep_unitImpulse_zero, real_inner_comm, hk01]
  · simp only [h1, augBasis_succ]
    dsimp only [φ]; rw [inputConvRep_unitImpulse_zero, hk11]

/-- Linear independence of `augBasis φ₀ φ` in `ScalarRKHS (kernelTCDT (1 / 2 : ℝ))` for the unit
impulse input at `t₁ = 0`. -/
theorem linearIndependent_augBasis_tcHalf_unitImpulse :
    let H := ScalarRKHS (kernelTCDT (1 / 2 : ℝ))
    let φ₀ : H := dcRepDT integrable_rkhsScalarKernel_tcHalf
    let φ : Fin 1 → H := fun _ ↦ inputConvRep (convOpDTAtRestCLM H
      (fun τ : ℤ ↦ if τ = 0 then (1 : ℝ) else 0) unitImpulse_atRest 0)
    LinearIndependent ℝ (augBasis φ₀ φ) :=
  linearIndependent_of_gram2x2 gramMatrixPhi_tcHalf_unitImpulse

/-- Explicit closed-form KKT solution `x⋆ = ![1 / 4, -1 / 4]` and `γ⋆ = -1 / 4` on
`ScalarRKHS (kernelTCDT (1 / 2 : ℝ))` with unit impulse input, `y = ![0]`, `λ = 1`, `δ = 1`. -/
theorem closedFormXStar_tcHalf_unitImpulse :
    let H := ScalarRKHS (kernelTCDT (1 / 2 : ℝ))
    let φ₀ : H := dcRepDT integrable_rkhsScalarKernel_tcHalf
    let φ : Fin 1 → H := fun _ ↦ inputConvRep (convOpDTAtRestCLM H
      (fun τ : ℤ ↦ if τ = 0 then (1 : ℝ) else 0) unitImpulse_atRest 0)
    closedFormXStar φ₀ φ ![0] 1 1 = ![1 / 4, -(1 / 4)] ∧
      closedFormGammaStar φ₀ φ ![0] 1 1 = -(1 / 4) :=
  closedFormXStar_of_gram2x2 gramMatrixPhi_tcHalf_unitImpulse

/-- Joint non-vacuity instantiation of `exists_isMinOn_infiniteDimObjective`,
`existsUnique_isMinOn_infiniteDimObjective`, `existsUnique_isMinOn_infiniteDimQuadObj_and_kkt`,
and `isMinOn_infiniteDimQuadObj_closedFormGStar` on `ScalarRKHS (kernelTCDT (1 / 2 : ℝ))`. -/
theorem jointNonVacuity_mainOptimization_tcHalf :
    let H := ScalarRKHS (kernelTCDT (1 / 2 : ℝ))
    let φ₀ : H := dcRepDT integrable_rkhsScalarKernel_tcHalf
    let φ : Fin 1 → H := fun _ ↦ inputConvRep (convOpDTAtRestCLM H
      (fun τ : ℤ ↦ if τ = 0 then (1 : ℝ) else 0) unitImpulse_atRest 0)
    let gStar : H := closedFormGStar φ₀ φ ![0] 1 1
    (∃ g ∈ steadyStateConstraintSet φ₀ 1 1,
      IsMinOn (infiniteDimObjective φ empiricalLossSq ![0] 1 (fun r ↦ r ^ 2))
        (steadyStateConstraintSet φ₀ 1 1) g ∧
      ∃ x ∈ finiteDimConstraintSet φ₀ φ 1 1, g = paramExpansion φ₀ φ x ∧
        IsMinOn (finiteDimObjective φ₀ φ empiricalLossSq ![0] 1 (fun r ↦ r ^ 2))
          (finiteDimConstraintSet φ₀ φ 1 1) x) ∧
    (∃! g : H, g ∈ steadyStateConstraintSet φ₀ 1 1 ∧
      IsMinOn (infiniteDimObjective φ empiricalLossSq ![0] 1 (fun r ↦ r ^ 2))
        (steadyStateConstraintSet φ₀ 1 1) g) ∧
    (∃! g : H, ⟪φ₀, g⟫_ℝ = 1 ∧
      IsMinOn (infiniteDimQuadObj φ ![0] 1) {g' : H | ⟪φ₀, g'⟫_ℝ = 1} g ∧
      ∃ x γ, g = paramExpansion φ₀ φ x ∧ SatisfiesKKT φ₀ φ ![0] 1 1 x γ) ∧
    gStar ≠ 0 ∧ dcGainDT ⇑gStar = 1 ∧ closedFormXStar φ₀ φ ![0] 1 1 = ![1 / 4, -(1 / 4)] ∧
    IsMinOn (infiniteDimQuadObj φ ![0] 1) {g' : H | ⟪φ₀, g'⟫_ℝ = 1} gStar ∧
    infiniteDimQuadObj φ ![0] 1 gStar < infiniteDimQuadObj φ ![0] 1 ((1 / 6 : ℝ) • φ₀) := by
  intro H φ₀ φ gStar
  have hli := linearIndependent_augBasis_tcHalf_unitImpulse
  have hφ₀ : φ₀ ≠ 0 := phiZero_ne_zero_of_linearIndependent hli
  have hsconv : StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (fun r : ℝ ↦ r ^ 2) := by
    refine ⟨convex_Ici 0, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have hpos := mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hxy))
    have h1 : (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
      ring
    rw [hab, one_mul] at h1; linarith
  have hsmono : StrictMonoOn (fun r : ℝ ↦ r ^ 2) (Set.Ici (0 : ℝ)) := fun x hx y hy hlt ↦
    sq_lt_sq.mpr (by rwa [abs_of_nonneg hx, abs_of_nonneg hy])
  have hex := exists_isMinOn_infiniteDimObjective (φ₀ := φ₀) (φ := φ)
    (fun v ↦ empiricalLossSq_nonneg v ![0]) (convexOn_empiricalLossSq ![0])
    one_pos hsconv.convexOn hsmono hφ₀ (le_rfl : (1 : ℝ) ≤ 1)
  have hexu := (existsUnique_isMinOn_infiniteDimObjective (φ₀ := φ₀) (φ := φ)
    (fun v ↦ empiricalLossSq_nonneg v ![0]) (convexOn_empiricalLossSq ![0])
    one_pos hsconv hsmono hφ₀ (le_rfl : (1 : ℝ) ≤ 1)).1
  have hexu_quad := existsUnique_isMinOn_infiniteDimQuadObj_and_kkt (φ₀ := φ₀) (φ := φ)
    ![0] 1 hφ₀ one_pos
  obtain ⟨hfeas, hmin, hstrict⟩ :=
    isMinOn_infiniteDimQuadObj_closedFormGStar (φ₀ := φ₀) (φ := φ) ![0] 1 hli one_pos
  have hx := closedFormXStar_tcHalf_unitImpulse
  have hgStar_ne : gStar ≠ 0 := fun h0 ↦ by
    have hx0 := (paramExpansion_eq_zero_iff_of_linearIndependent hli _).mp
      (by simpa [gStar, closedFormGStar_def] using h0)
    have hval := congrFun hx0 0; rw [hx.1] at hval; norm_num at hval
  have hdc : dcGainDT ⇑gStar = 1 := by
    rw [dcGainDT_eq_inner_dcRepDT integrable_rkhsScalarKernel_tcHalf, hfeas]
  have hother_feas : ⟪φ₀, (1 / 6 : ℝ) • φ₀⟫_ℝ = 1 := by
    have hnorm : ‖φ₀‖ ^ 2 = 6 := by
      rw [norm_dcRepDT_sq_kernelTCDT (by norm_num) (by norm_num), normPhiZeroTCDT_half]
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hnorm]; norm_num
  have hother_ne : (1 / 6 : ℝ) • φ₀ ≠ gStar := fun heq ↦ by
    have hparam : (1 / 6 : ℝ) • φ₀ = paramExpansion φ₀ φ ![1 / 6, 0] := by
      simp [paramExpansion_def, Fin.sum_univ_two]
    dsimp only [gStar] at heq; rw [hparam, closedFormGStar_def] at heq
    have hx_sub : paramExpansion φ₀ φ (![1 / 6, 0] - closedFormXStar φ₀ φ ![0] 1 1) = 0 := by
      rw [paramExpansion_sub, heq, sub_self]
    have hx_eq := sub_eq_zero.mp ((paramExpansion_eq_zero_iff_of_linearIndependent hli _).mp hx_sub)
    have hval := congrFun hx_eq 0; rw [hx.1] at hval; norm_num at hval
  exact ⟨hex, hexu, hexu_quad, hgStar_ne, hdc, hx.1, hmin, hstrict _ hother_feas hother_ne⟩

end JointNonVacuity

/-! ### Section 3: Genuine RKHS Counterexample Witnesses -/

section NoteWitnesses

open scoped TCDTHalf

/-- The input signal `τ ↦ if τ = 0 then (-4 : ℝ) else if τ = 1 then 3 else 0` is initially at
rest. -/
theorem erratum1_input_atRest :
    ∀ τ : ℤ, τ < 0 → (if τ = 0 then (-4 : ℝ) else if τ = 1 then 3 else 0) = 0 := by
  intro τ hτ; simp [ne_of_lt hτ, show τ ≠ 1 by omega]

private lemma erratum1_phi_zero_eq :
    inputConvRep (convOpDTAtRestCLM (ScalarRKHS (kernelTCDT (1 / 2 : ℝ)))
      (fun τ : ℤ ↦ if τ = 0 then (-4 : ℝ) else if τ = 1 then 3 else 0)
      erratum1_input_atRest 1) =
      (3 : ℝ) • rkhsSection (ScalarRKHS (kernelTCDT (1 / 2 : ℝ))) 0 -
        (4 : ℝ) • rkhsSection (ScalarRKHS (kernelTCDT (1 / 2 : ℝ))) 1 := by
  rw [inputConvRep_convOpDTAtRestCLM, Finset.sum_range_succ, Finset.sum_range_one]
  norm_num [sub_eq_add_neg, add_comm]

/-- **Note 2 (`sec_04_MainOptimization.tex`, lines 150, 163–165, and 340–359;
`sec_99_Appendix.tex`, line 414)**: All standing assumptions of the Main
Theorem hold jointly on `H := ScalarRKHS (kernelTCDT (1 / 2))` with Huber empirical loss
(`σ = 1 / √5`, `y = ![10]`), `λ = 1`, convex strictly increasing regularizer `ρ = id` (`0 ≤ ρ r`
for `r ≥ 0`), and `δ_low = δ_high = 0`, yet both `0` and `φ 0 ≠ 0` minimize the objective in
`steadyStateConstraintSet φ₀ 0 0`. -/
theorem not_existsUnique_isMinOn_infiniteDimObjective_huber_id :
    let H := ScalarRKHS (kernelTCDT (1 / 2 : ℝ))
    let u : ℤ → ℝ := fun τ ↦ if τ = 0 then -4 else if τ = 1 then 3 else 0
    let φ₀ : H := dcRepDT integrable_rkhsScalarKernel_tcHalf
    let φ : Fin 1 → H := fun _ ↦
      inputConvRep (convOpDTAtRestCLM H u erratum1_input_atRest 1)
    let σ : ℝ := (Real.sqrt 5)⁻¹
    IsNonzeroIntegralKernelDT (rkhsScalarKernel H) ∧
      (0 < σ ∧ (∀ v : Fin 1 → ℝ, 0 ≤ huberEmpiricalLoss σ v ![10]) ∧
        ConvexOn ℝ Set.univ (fun v ↦ huberEmpiricalLoss σ v ![10])) ∧
      ((0 : ℝ) < 1 ∧ (∀ r ∈ Set.Ici (0 : ℝ), 0 ≤ (id : ℝ → ℝ) r) ∧
        ConvexOn ℝ (Set.Ici (0 : ℝ)) id ∧
        StrictMonoOn (id : ℝ → ℝ) (Set.Ici 0) ∧ (0 : ℝ) ≤ 0) ∧
      (⟪φ₀, φ 0⟫_ℝ = 0 ∧ ‖φ 0‖ ^ 2 = 5 ∧ φ 0 ≠ 0) ∧
      (0 : H) ∈ steadyStateConstraintSet φ₀ 0 0 ∧
      φ 0 ∈ steadyStateConstraintSet φ₀ 0 0 ∧
      IsMinOn (infiniteDimObjective φ (huberEmpiricalLoss σ) ![10] 1 id)
        (steadyStateConstraintSet φ₀ 0 0) 0 ∧
      IsMinOn (infiniteDimObjective φ (huberEmpiricalLoss σ) ![10] 1 id)
        (steadyStateConstraintSet φ₀ 0 0) (φ 0) ∧
      ¬ ∃! gStar : H,
        gStar ∈ steadyStateConstraintSet φ₀ 0 0 ∧
          IsMinOn (infiniteDimObjective φ (huberEmpiricalLoss σ) ![10] 1 id)
            (steadyStateConstraintSet φ₀ 0 0) gStar := by
  intro H u φ₀ φ σ
  have hker_nz : IsNonzeroIntegralKernelDT (rkhsScalarKernel H) := by
    rw [show rkhsScalarKernel H = kernelTCDT (1 / 2 : ℝ) from
      funext fun s ↦ funext fun t ↦ rkhsScalarKernel_scalarRKHS _ s t]
    exact isNonzeroIntegralKernelDT_kernelTCDT (by norm_num) (by norm_num)
  have hsqrt5_pos : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt5_gt1 : 1 < Real.sqrt 5 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hσ_pos : 0 < σ := inv_pos.mpr hsqrt5_pos
  have hσ_lt1 : σ < 1 := inv_lt_one_of_one_lt₀ hsqrt5_gt1
  have hphi_eq : φ 0 = (3 : ℝ) • rkhsSection H 0 - (4 : ℝ) • rkhsSection H 1 := erratum1_phi_zero_eq
  have hk00 : ⟪rkhsSection H 0, rkhsSection H 0⟫_ℝ = 1 := by
    rw [inner_rkhsSection_rkhsSection, rkhsScalarKernel_scalarRKHS, kernelTCDT_self]; norm_num
  have hk01 : ⟪rkhsSection H 0, rkhsSection H 1⟫_ℝ = 1 / 2 := by
    rw [inner_rkhsSection_rkhsSection, rkhsScalarKernel_scalarRKHS, kernelTCDT_apply]; norm_num
  have hk10 : ⟪rkhsSection H 1, rkhsSection H 0⟫_ℝ = 1 / 2 := by rw [real_inner_comm, hk01]
  have hk11 : ⟪rkhsSection H 1, rkhsSection H 1⟫_ℝ = 1 / 2 := by
    rw [inner_rkhsSection_rkhsSection, rkhsScalarKernel_scalarRKHS, kernelTCDT_self]; norm_num
  have horth : ⟪φ₀, φ 0⟫_ℝ = 0 := by
    rw [hphi_eq, inner_sub_right, real_inner_smul_right, real_inner_smul_right, inner_rkhsSection,
      inner_rkhsSection, dcRepDT_apply_kernelTCDT (by norm_num) (by norm_num),
      dcRepDT_apply_kernelTCDT (by norm_num) (by norm_num), phiZeroTCDT_half_zero,
      phiZeroTCDT_half_one]; norm_num
  have hnorm_sq : ‖φ 0‖ ^ 2 = 5 := by
    rw [← real_inner_self_eq_norm_sq, hphi_eq]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hk00, hk01, hk10, hk11]; norm_num
  have hnorm : ‖φ 0‖ = Real.sqrt 5 := by rw [← Real.sqrt_sq (norm_nonneg (φ 0)), hnorm_sq]
  have hne_zero : φ 0 ≠ 0 := fun h0 ↦ by
    rw [h0, norm_zero] at hnorm_sq; norm_num at hnorm_sq
  have hlb : ∀ g : H, 10 * σ - (1 / 2 : ℝ) * σ ^ 2 ≤
      infiniteDimObjective φ (huberEmpiricalLoss σ) ![10] 1 id g := fun g ↦ by
    have hfen := fenchel_le_huberLoss (σ := σ) (e := ⟪φ 0, g⟫_ℝ - 10) (v := -σ)
      (by rw [abs_neg, abs_of_pos hσ_pos])
    have hmul : σ * ⟪φ 0, g⟫_ℝ ≤ ‖g‖ := by
      have h := mul_le_mul_of_nonneg_left (by simpa [hnorm] using real_inner_le_norm (φ 0) g)
        hσ_pos.le
      rwa [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hsqrt5_pos), one_mul] at h
    rw [infiniteDimObjective_def, huberEmpiricalLoss_def, Fin.sum_univ_one, Matrix.cons_val_zero,
      radialRegularizer_apply, id_eq, one_mul]; linarith
  have hval0 : infiniteDimObjective φ (huberEmpiricalLoss σ) ![10] 1 id 0 =
      10 * σ - (1 / 2 : ℝ) * σ ^ 2 := by
    rw [infiniteDimObjective_def, huberEmpiricalLoss_def, Fin.sum_univ_one, Matrix.cons_val_zero,
      inner_zero_right, zero_sub, huberLoss_neg,
      huberLoss_of_lt_abs (by rw [abs_of_pos (by norm_num)]; linarith),
      abs_of_pos (by norm_num : (0 : ℝ) < 10), radialRegularizer_apply, id_eq, norm_zero,
      mul_zero, add_zero]; ring
  have hval_phi : infiniteDimObjective φ (huberEmpiricalLoss σ) ![10] 1 id (φ 0) =
      10 * σ - (1 / 2 : ℝ) * σ ^ 2 := by
    rw [infiniteDimObjective_def, huberEmpiricalLoss_def, Fin.sum_univ_one, Matrix.cons_val_zero,
      real_inner_self_eq_norm_sq, hnorm_sq, show (5 : ℝ) - 10 = -5 by norm_num,
      huberLoss_neg,
      huberLoss_of_lt_abs (by rw [abs_of_pos (by norm_num)]; linarith),
      abs_of_pos (by norm_num : (0 : ℝ) < 5), radialRegularizer_apply, id_eq, hnorm, one_mul]
    have hsq5 : Real.sqrt 5 = 5 * σ := by
      calc Real.sqrt 5 = (Real.sqrt 5 * Real.sqrt 5) * σ := by
            rw [mul_assoc, mul_inv_cancel₀ (ne_of_gt hsqrt5_pos), mul_one]
        _ = 5 * σ := by rw [Real.mul_self_sqrt (by norm_num)]
    rw [hsq5]; ring
  have hmem0 : (0 : H) ∈ steadyStateConstraintSet φ₀ 0 0 := by
    simp [mem_steadyStateConstraintSet_iff]
  have hmem_phi : φ 0 ∈ steadyStateConstraintSet φ₀ 0 0 := by
    simp [mem_steadyStateConstraintSet_iff, horth]
  have hmin0 : IsMinOn (infiniteDimObjective φ (huberEmpiricalLoss σ) ![10] 1 id)
      (steadyStateConstraintSet φ₀ 0 0) 0 := fun g _ ↦ by rw [hval0]; exact hlb g
  have hmin_phi : IsMinOn (infiniteDimObjective φ (huberEmpiricalLoss σ) ![10] 1 id)
      (steadyStateConstraintSet φ₀ 0 0) (φ 0) := fun g _ ↦ by rw [hval_phi]; exact hlb g
  have hnot_uniq : ¬ ∃! gStar : H, gStar ∈ steadyStateConstraintSet φ₀ 0 0 ∧
      IsMinOn (infiniteDimObjective φ (huberEmpiricalLoss σ) ![10] 1 id)
        (steadyStateConstraintSet φ₀ 0 0) gStar := by
    rintro ⟨gStar, _, hgStar_uniq⟩
    exact hne_zero ((hgStar_uniq (φ 0) ⟨hmem_phi, hmin_phi⟩).trans
      (hgStar_uniq 0 ⟨hmem0, hmin0⟩).symm)
  exact ⟨hker_nz, ⟨hσ_pos, fun v ↦ huberEmpiricalLoss_nonneg hσ_pos.le v ![10],
    convexOn_huberEmpiricalLoss hσ_pos.le ![10]⟩,
    ⟨one_pos, fun _ hr ↦ hr, convexOn_id (convex_Ici (0 : ℝ)), strictMonoOn_id, le_rfl⟩,
    ⟨horth, hnorm_sq, hne_zero⟩, hmem0, hmem_phi, hmin0, hmin_phi, hnot_uniq⟩

/-- **Note 3 (`sec_04_MainOptimization.tex`, Corollary `\ref{cor:main_thm_SE}`, lines
396–403)**: On `ScalarRKHS (kernelTCDT (1 / 2 : ℝ))` with unit impulse
input at `t₁ = 0`, `y = ![0]`, `λ = 1`, and `δ = 1`, `a₀ ⬝ᵥ printedEq35XStar = 116 ≠ 1`,
violating `a₀ᵀ x = δ`, whereas `closedFormXStar` satisfies `a₀ ⬝ᵥ closedFormXStar = 1` and
minimizes the quadratic program. -/
theorem printedEq35XStar_violates_constraint_tcHalf :
    let H := ScalarRKHS (kernelTCDT (1 / 2 : ℝ))
    let φ₀ : H := dcRepDT integrable_rkhsScalarKernel_tcHalf
    let φ : Fin 1 → H := fun _ ↦ inputConvRep (convOpDTAtRestCLM H
      (fun τ : ℤ ↦ if τ = 0 then (1 : ℝ) else 0) unitImpulse_atRest 0)
    LinearIndependent ℝ (augBasis φ₀ φ) ∧ (0 : ℝ) < 1 ∧
      firstColA0 φ₀ φ ⬝ᵥ printedEq35XStar φ₀ φ ![0] 1 1 = 116 ∧
      firstColA0 φ₀ φ ⬝ᵥ printedEq35XStar φ₀ φ ![0] 1 1 ≠ 1 ∧
      firstColA0 φ₀ φ ⬝ᵥ closedFormXStar φ₀ φ ![0] 1 1 = 1 ∧
      ⟪φ₀, closedFormGStar φ₀ φ ![0] 1 1⟫_ℝ = 1 ∧
      IsMinOn (infiniteDimQuadObj φ ![0] 1) {g : H | ⟪φ₀, g⟫_ℝ = 1}
        (closedFormGStar φ₀ φ ![0] 1 1) := by
  intro H φ₀ φ
  have hgram := gramMatrixPhi_tcHalf_unitImpulse
  have hli := linearIndependent_augBasis_tcHalf_unitImpulse
  have hQ : ∀ a b, quadMatrixQ φ₀ φ 1 a b = ![![10, 4], ![4, 2]] a b :=
    fun a b ↦ congrFun (congrFun (quadMatrixQ_of_gram2x2 hgram) a) b
  have ha0_eq : firstColA0 φ₀ φ = ![6, 2] := firstColA0_of_gram2x2 hgram
  have ha0 : ∀ a, firstColA0 φ₀ φ a = ![6, 2] a := fun a ↦ congrFun ha0_eq a
  have hQ_det : IsUnit (quadMatrixQ φ₀ φ 1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_quadMatrixQ hli one_pos).isUnit
  have hQ_mul : (quadMatrixQ φ₀ φ 1).mulVec ![1, -1] = firstColA0 φ₀ φ := by
    ext i; rw [Matrix.mulVec, dotProduct]; simp_rw [hQ, ha0]
    fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num
  have hQ_inv_a0 : (quadMatrixQ φ₀ φ 1)⁻¹.mulVec (firstColA0 φ₀ φ) = ![1, -1] := by
    rw [← hQ_mul, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hQ_det, Matrix.one_mulVec]
  have hQ_inv_y : (quadMatrixQ φ₀ φ 1)⁻¹.mulVec ((subMatrixA φ₀ φ)ᵀ.mulVec ![0]) = 0 := by
    rw [show (![0] : Fin 1 → ℝ) = 0 from by ext i; fin_cases i; rfl, Matrix.mulVec_zero,
      Matrix.mulVec_zero]
  have hQ_a0 : (quadMatrixQ φ₀ φ 1).mulVec (firstColA0 φ₀ φ) = ![68, 28] := by
    ext i; rw [Matrix.mulVec, dotProduct]; simp_rw [hQ, ha0]
    fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num
  have hdot_printed : firstColA0 φ₀ φ ⬝ᵥ printedEq35XStar φ₀ φ ![0] 1 1 = 116 := by
    rw [printedEq35XStar_def, hQ_inv_y, hQ_inv_a0, hQ_a0, ha0_eq]
    simp [dotProduct, Fin.sum_univ_two]; norm_num
  have hdot_closed : firstColA0 φ₀ φ ⬝ᵥ closedFormXStar φ₀ φ ![0] 1 1 = 1 := by
    rw [closedFormXStar_tcHalf_unitImpulse.1, ha0_eq]; simp [dotProduct, Fin.sum_univ_two]; norm_num
  obtain ⟨hfeas, hmin, _⟩ :=
    isMinOn_infiniteDimQuadObj_closedFormGStar (φ₀ := φ₀) (φ := φ) ![0] 1 hli one_pos
  exact ⟨hli, one_pos, hdot_printed, by rw [hdot_printed]; norm_num, hdot_closed, hfeas, hmin⟩

/-- At `e = 0` with `0 ≤ σ`, the pseudo-Huber loss equals `σ - σ ^ 2`. -/
theorem pseudoHuberLoss_zero_of_nonneg {σ : ℝ} (hσ : 0 ≤ σ) :
    pseudoHuberLoss σ 0 = σ - σ ^ 2 := by
  rw [pseudoHuberLoss_def, zero_pow two_ne_zero, zero_add, Real.sqrt_sq hσ]

/-- **Note 1 (`sec_04_MainOptimization.tex`, lines 158–159)**:
whenever `1 < σ`, `pseudoHuberLoss σ 0 < 0`, refuting the stated codomain `ℝ₊`. -/
theorem pseudoHuberLoss_neg_of_one_lt {σ : ℝ} (hσ : 1 < σ) : pseudoHuberLoss σ 0 < 0 := by
  rw [pseudoHuberLoss_zero_of_nonneg (zero_le_one.trans hσ.le)]; nlinarith

/-- Concrete pseudo-Huber negativity witness: `pseudoHuberLoss 2 0 = -2`. -/
theorem pseudoHuberLoss_two_zero : pseudoHuberLoss 2 0 = -2 := by
  rw [pseudoHuberLoss_zero_of_nonneg (by norm_num)]; norm_num

/-- Sharp global lower bound for `pseudoHuberLoss`: for all `0 ≤ σ` and `e : ℝ`,
`σ - σ ^ 2 ≤ pseudoHuberLoss σ e` (attained at `e = 0`). -/
theorem sigma_sub_sq_le_pseudoHuberLoss {σ : ℝ} (hσ : 0 ≤ σ) (e : ℝ) :
    σ - σ ^ 2 ≤ pseudoHuberLoss σ e := by
  rw [pseudoHuberLoss_def]
  have hsqrt : σ ≤ Real.sqrt (e ^ 2 + σ ^ 2) := by
    conv_lhs => rw [← Real.sqrt_sq hσ]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg e))
  linarith

end NoteWitnesses

end Papers.arxiv_2111_00409
