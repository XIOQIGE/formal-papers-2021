module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyungjun Choi, Seung-Yeal Ha, Hansol Park,
   "Emergent behaviors of discrete Lohe aggregation flows", arXiv:2110.12366 (v3),
   https://arxiv.org/abs/2110.12366. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_12366.Thresholds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Scalar Kuramoto Reduction and Homogeneous Discrete Lohe Matrix Aggregation

Formalizes the `d = 1` reduction of Discrete Lohe Matrix Model A to the discrete Kuramoto model
from Section 4.2 and complete state aggregation with exponential convergence rate for the
homogeneous discrete Lohe matrix model from Section 5.2 of `arXiv:2110.12366v3`, proved under
standard Lean axioms.

## Main declarations

- Scalar `d = 1` Kuramoto reduction (Section 4.2): `unitPhaseMatrix`, `scalarHamiltonian`,
  `discreteKuramotoStep`, `discreteKuramotoFlow`, `dlmAStep_unitPhaseMatrix`,
  `dlmAFlow_unitPhaseMatrix`.
- Exponential-step trace expansion: `couplingTermA`, `homogTermA`,
  `im_trace_binomMatrixDiff_add_eq_zero`, `summable_couplingTermA_series`,
  `frobNorm_exp_skew_mul_sub_sq`, `summable_homogTermA_series`,
  `frobNorm_homogDlmStep_sub_sq_eq`.
- First-order and higher-order trace estimates: `couplingTermA_one_eq`, `homogTermA_one_eq`,
  `homogTermA_one_ge_opNorm`, `homogTermA_one_ge_ensembleDiam`, `couplingTermA_succ_eq`,
  `abs_couplingTermA_succ_le`, `abs_couplingTermA_skewCoupling_succ_le`, `abs_homogTermA_le`.
- One-step contraction and complete aggregation: `frobNorm_exp_skew_mul_sub_sq_le_tsum`,
  `frobNorm_exp_skew_mul_sub_sq_le`, `frobNorm_homogDlmStep_sub_sq_le`,
  `ensembleDiam_homogDlmStep_le`, `ensembleDiam_homogDlmFlow_le`,
  `homogDlmFlow_complete_aggregation`, `dlmAFlow_zero_complete_aggregation`,
  `dlmBFlow_zero_complete_aggregation`, `dlmCFlow_zero_complete_aggregation`,
  `exists_homogDlmFlow_aggregation_witness`.

## Source correspondence

Corresponds to Sections 4.2 and 5.2 of `main.tex`
(`arXiv:2110.12366v3`):
- Discrete Model A scalar reduction `(D-2-3)`–`(D-2-4)` (lines 770–782).
- Pairwise squared Frobenius expansion `(D-9)` and general coupling analogue `(D-16-3)`.
- First-order estimate Lemma 5.6 (`\label{L5.5}`, `(D-9-1)`–`(D-9-3)`) and higher-order estimate
  Lemma 5.7 (`\label{L5.6}`, `(D-10)`) with Model C analogue `(D-16-4)`.
- One-step contraction `(D-12)` / `(D-12-2)`, complete state aggregation Theorem 5.8, and Remark
  5.9 on zero-Hamiltonian Models A, B, and C (lines 1064–1094).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_12366

open Filter Topology
open scoped Matrix

/-! ### Section 4.2: Scalar `d = 1` Reduction of Model A to the Discrete Kuramoto Model -/

section ScalarKuramotoReduction

variable {N : ℕ}

/-- Scalar `1 × 1` unitary phase matrix `e^{-\mathrm{i} \theta}` from `(D-2-3)`. -/
noncomputable def unitPhaseMatrix (θ : ℝ) : Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.of ![![Complex.exp (-(Complex.I * (θ : ℂ)))]]

theorem unitPhaseMatrix_def (θ : ℝ) :
    unitPhaseMatrix θ = Matrix.of ![![Complex.exp (-(Complex.I * (θ : ℂ)))]] := by rfl

@[simp]
theorem unitPhaseMatrix_apply (θ : ℝ) (a b : Fin 1) :
    unitPhaseMatrix θ a b = Complex.exp (-(Complex.I * (θ : ℂ))) := by
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0, unitPhaseMatrix_def]; rfl

/-- `unitPhaseMatrix θ` belongs to `\mathbf{U}(1)`. -/
theorem unitPhaseMatrix_mem_unitaryGroup (θ : ℝ) :
    unitPhaseMatrix θ ∈ Matrix.unitaryGroup (Fin 1) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext a b
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0]
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_apply, unitPhaseMatrix_apply, Matrix.one_apply_eq, Complex.star_def,
    ← Complex.exp_conj]
  have hconj : (starRingEnd ℂ) (-(Complex.I * (θ : ℂ))) = Complex.I * (θ : ℂ) := by simp
  rw [hconj, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

/-- Scalar `1 × 1` Hamiltonian matrix `\nu` from `(D-2-3)`. -/
def scalarHamiltonian (ν : ℝ) : Matrix (Fin 1) (Fin 1) ℂ :=
  Matrix.of ![![(ν : ℂ)]]

theorem scalarHamiltonian_def (ν : ℝ) :
    scalarHamiltonian ν = Matrix.of ![![(ν : ℂ)]] := by rfl

@[simp]
theorem scalarHamiltonian_apply (ν : ℝ) (a b : Fin 1) :
    scalarHamiltonian ν a b = (ν : ℂ) := by
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0, scalarHamiltonian_def]; rfl

/-- `scalarHamiltonian ν` is Hermitian. -/
theorem isHermitian_scalarHamiltonian (ν : ℝ) : (scalarHamiltonian ν).IsHermitian := by
  ext a b; simp

/-- One-step update of the discrete Kuramoto model `(C-5-1)`:
`\theta_i(n+1) = \theta_i(n) + \nu_i h + \frac{\kappa h}{N} \sum_{j=1}^N \sin(\theta_j - \theta_i)`.
-/
noncomputable def discreteKuramotoStep (ν : Fin N → ℝ) (κ h : ℝ)
    (θ : Fin N → ℝ) (i : Fin N) : ℝ :=
  θ i + ν i * h + (κ * h / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ j - θ i)

theorem discreteKuramotoStep_def (ν : Fin N → ℝ) (κ h : ℝ)
    (θ : Fin N → ℝ) (i : Fin N) :
    discreteKuramotoStep ν κ h θ i =
      θ i + ν i * h + (κ * h / (N : ℝ)) * ∑ j : Fin N, Real.sin (θ j - θ i) := by rfl

/-- Trajectory of the discrete Kuramoto model `(C-5-1)`. -/
noncomputable def discreteKuramotoFlow (ν : Fin N → ℝ) (κ h : ℝ)
    (θ₀ : Fin N → ℝ) : ℕ → Fin N → ℝ
  | 0 => θ₀
  | n + 1 => discreteKuramotoStep ν κ h (discreteKuramotoFlow ν κ h θ₀ n)

@[simp]
theorem discreteKuramotoFlow_zero (ν : Fin N → ℝ) (κ h : ℝ) (θ₀ : Fin N → ℝ) :
    discreteKuramotoFlow ν κ h θ₀ 0 = θ₀ := by rfl

@[simp]
theorem discreteKuramotoFlow_succ (ν : Fin N → ℝ) (κ h : ℝ) (θ₀ : Fin N → ℝ) (n : ℕ) :
    discreteKuramotoFlow ν κ h θ₀ (n + 1) =
      discreteKuramotoStep ν κ h (discreteKuramotoFlow ν κ h θ₀ n) := by rfl

private theorem exp_fin_one_apply (M : Matrix (Fin 1) (Fin 1) ℂ) (a b : Fin 1) :
    NormedSpace.exp M a b = Complex.exp (M 0 0) := by
  let z : ℂ := M 0 0
  have hM : M = Matrix.diagonal (fun _ ↦ z) := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.diagonal_apply_eq]
  change NormedSpace.exp M a b = Complex.exp z
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0, hM, Matrix.exp_diagonal,
    Matrix.diagonal_apply_eq, Pi.coe_exp, Complex.exp_eq_exp_ℂ]

/-- Exact `d = 1` reduction `(D-2-4)` of `dlmAStep` on `unitPhaseMatrix` configurations to
`discreteKuramotoStep`. -/
theorem dlmAStep_unitPhaseMatrix (ν : Fin N → ℝ) (κ h : ℝ) (θ : Fin N → ℝ) (i : Fin N) :
    dlmAStep (fun k ↦ scalarHamiltonian (ν k)) κ h (fun k ↦ unitPhaseMatrix (θ k)) i =
      unitPhaseMatrix (discreteKuramotoStep ν κ h θ i) := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr i.pos.ne'
  ext a b
  rw [Subsingleton.elim a 0, Subsingleton.elim b 0, dlmAStep_def, Matrix.mul_apply,
    Fin.sum_univ_one, exp_fin_one_apply, unitPhaseMatrix_apply, unitPhaseMatrix_apply,
    ← Complex.exp_add]
  congr 1
  rw [Matrix.add_apply, Matrix.smul_apply, scalarHamiltonian_apply, Matrix.smul_apply,
    skewCoupling_eq_sum, Matrix.smul_apply, Matrix.sum_apply]
  have hpair : ∀ j : Fin N,
      (unitPhaseMatrix (θ j) * (unitPhaseMatrix (θ i))ᴴ -
        unitPhaseMatrix (θ i) * (unitPhaseMatrix (θ j))ᴴ) 0 0 =
      -(2 : ℂ) * Complex.I * (Real.sin (θ j - θ i) : ℂ) := fun j ↦ by
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply,
      unitPhaseMatrix_apply, Complex.star_def, ← Complex.exp_conj]
    have hc1 : (starRingEnd ℂ) (-(Complex.I * (θ i : ℂ))) = Complex.I * (θ i : ℂ) := by simp
    have hc2 : (starRingEnd ℂ) (-(Complex.I * (θ j : ℂ))) = Complex.I * (θ j : ℂ) := by simp
    rw [hc1, hc2, ← Complex.exp_add, ← Complex.exp_add]
    have ha1 : -(Complex.I * (θ j : ℂ)) + Complex.I * (θ i : ℂ) =
        -((θ j - θ i : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have ha2 : -(Complex.I * (θ i : ℂ)) + Complex.I * (θ j : ℂ) =
        ((θ j - θ i : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [ha1, ha2, Complex.ofReal_sin, Complex.sin]
    field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring
  simp_rw [hpair, ← Finset.mul_sum, ← Complex.ofReal_sum]
  rw [discreteKuramotoStep_def]
  simp only [smul_eq_mul]; push_cast; field_simp [hN]; ring

/-- Trajectory-level `d = 1` reduction `(D-2-4)` of `dlmAFlow` to `discreteKuramotoFlow`. -/
theorem dlmAFlow_unitPhaseMatrix (ν : Fin N → ℝ) (κ h : ℝ) (θ₀ : Fin N → ℝ) (n : ℕ) :
    dlmAFlow (fun k ↦ scalarHamiltonian (ν k)) κ h (fun k ↦ unitPhaseMatrix (θ₀ k)) n =
      fun i ↦ unitPhaseMatrix (discreteKuramotoFlow ν κ h θ₀ n i) := by
  induction n with
  | zero => rw [dlmAFlow_zero, discreteKuramotoFlow_zero]
  | succ k ih =>
    rw [dlmAFlow_succ, discreteKuramotoFlow_succ, ih]
    funext i; exact dlmAStep_unitPhaseMatrix ν κ h (discreteKuramotoFlow ν κ h θ₀ k) i

end ScalarKuramotoReduction

/-! ### Section 5.2: Trace Series Expansion `(D-9)` and `(D-16-3)` -/

section TraceSeriesExpansion

variable {N d : ℕ}

/-- General degree-`m` trace coefficient `\widehat{\mathcal{A}}_m` from `(D-9)` and `(D-16-3)`
associated with coupling matrices `A` and unitary ensemble `V`. -/
noncomputable def couplingTermA (A V : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (i j : Fin N) (m : ℕ) : ℝ :=
  ((binomMatrixDiff (A j) (A i) m * V i * (V j)ᴴ).trace +
    (binomMatrixDiff (A i) (A j) m * V j * (V i)ᴴ).trace).re

theorem couplingTermA_def (A V : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (i j : Fin N) (m : ℕ) :
    couplingTermA A V i j m =
      ((binomMatrixDiff (A j) (A i) m * V i * (V j)ᴴ).trace +
        (binomMatrixDiff (A i) (A j) m * V j * (V i)ᴴ).trace).re := by rfl

/-- Homogeneous degree-`m` trace coefficient `\mathcal{A}_m` from `(D-9)`. -/
noncomputable def homogTermA (U : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (i j : Fin N) (m : ℕ) : ℝ :=
  couplingTermA (skewCoupling U) U i j m

theorem homogTermA_def (U : Fin N → Matrix (Fin d) (Fin d) ℂ) (i j : Fin N) (m : ℕ) :
    homogTermA U i j m = couplingTermA (skewCoupling U) U i j m := by rfl

/-- When `A i` and `A j` are skew-Hermitian, the complex trace sum defining `couplingTermA` is
purely real (its imaginary part vanishes). -/
theorem im_trace_binomMatrixDiff_add_eq_zero {A : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (V : Fin N → Matrix (Fin d) (Fin d) ℂ) {i j : Fin N}
    (hAi : (A i)ᴴ = -A i) (hAj : (A j)ᴴ = -A j) (m : ℕ) :
    ((binomMatrixDiff (A j) (A i) m * V i * (V j)ᴴ).trace +
      (binomMatrixDiff (A i) (A j) m * V j * (V i)ᴴ).trace).im = 0 := by
  have hconj : star (binomMatrixDiff (A j) (A i) m * V i * (V j)ᴴ).trace =
      (binomMatrixDiff (A i) (A j) m * V j * (V i)ᴴ).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, conjTranspose_binomMatrixDiff_of_skewHermitian hAj hAi,
      ← Matrix.mul_assoc, Matrix.trace_mul_comm (V j * (V i)ᴴ), ← Matrix.mul_assoc]
  rw [← hconj, Complex.add_im, Complex.star_def, Complex.conj_im, add_neg_cancel]

private noncomputable def traceMulReCLM (C : Matrix (Fin d) (Fin d) ℂ) :
    open scoped Matrix.Norms.Frobenius in Matrix (Fin d) (Fin d) ℂ →L[ℝ] ℝ := by
  open scoped Matrix.Norms.Frobenius in
  exact LinearMap.mkContinuous
    { toFun := fun M ↦ (M * C).trace.re
      map_add' := fun M₁ M₂ ↦ by simp [Matrix.add_mul]
      map_smul' := fun r M ↦ by simp }
    (Real.sqrt d * frobNorm C) fun M ↦ by
      rw [Real.norm_eq_abs, ← frobNorm_eq_norm]
      calc |(M * C).trace.re|
          ≤ ‖(M * C).trace‖ := Complex.abs_re_le_norm _
        _ ≤ Real.sqrt d * frobNorm (M * C) := norm_trace_le_sqrt_mul_frobNorm (M * C)
        _ ≤ Real.sqrt d * (frobNorm M * frobNorm C) :=
            mul_le_mul_of_nonneg_left (frobNorm_mul_le M C) (Real.sqrt_nonneg d)
        _ = (Real.sqrt d * frobNorm C) * frobNorm M := by ring

private theorem traceMulReCLM_apply (C M : Matrix (Fin d) (Fin d) ℂ) :
    traceMulReCLM C M = (M * C).trace.re := rfl

private theorem hasSum_couplingTermA_full (A V : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (β : ℝ) (i j : Fin N) :
    HasSum (fun m : ℕ ↦ (β ^ m / (m.factorial : ℝ)) * couplingTermA A V i j m)
      ((NormedSpace.exp (-(β : ℂ) • A j) * NormedSpace.exp ((β : ℂ) • A i) *
          V i * (V j)ᴴ).trace.re +
        (NormedSpace.exp (-(β : ℂ) • A i) * NormedSpace.exp ((β : ℂ) • A j) *
          V j * (V i)ᴴ).trace.re) := by
  open scoped Matrix.Norms.Frobenius in
  have h1 : HasSum (fun m : ℕ ↦
      ((β ^ m / (m.factorial : ℝ) : ℝ) : ℂ) • binomMatrixDiff (A j) (A i) m)
      (NormedSpace.exp (-(β : ℂ) • A j) * NormedSpace.exp ((β : ℂ) • A i)) := by
    rw [exp_neg_smul_mul_exp_smul_eq_tsum]
    exact (summable_binomMatrixDiff_series (A j) (A i) β).hasSum
  have h2 : HasSum (fun m : ℕ ↦
      ((β ^ m / (m.factorial : ℝ) : ℝ) : ℂ) • binomMatrixDiff (A i) (A j) m)
      (NormedSpace.exp (-(β : ℂ) • A i) * NormedSpace.exp ((β : ℂ) • A j)) := by
    rw [exp_neg_smul_mul_exp_smul_eq_tsum]
    exact (summable_binomMatrixDiff_series (A i) (A j) β).hasSum
  have hadd := ((traceMulReCLM (V i * (V j)ᴴ)).hasSum h1).add
    ((traceMulReCLM (V j * (V i)ᴴ)).hasSum h2)
  simp only [traceMulReCLM_apply, ← Matrix.mul_assoc] at hadd
  refine hadd.congr_fun fun m ↦ ?_
  have hsmul : ∀ (r : ℝ) (M : Matrix (Fin d) (Fin d) ℂ),
      (((r : ℂ) • M).trace).re = r * M.trace.re := fun r M ↦ by
    have hrm : (r : ℂ) • M = r • M := by ext a b; simp [Complex.real_smul]
    rw [hrm, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
  rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, hsmul, hsmul,
    ← mul_add, couplingTermA_def, Complex.add_re]

private theorem hasSum_couplingTermA_series (A V : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (β : ℝ) (i j : Fin N) :
    HasSum (fun m : ℕ ↦
      (β ^ (m + 1) / ((m + 1).factorial : ℝ)) * couplingTermA A V i j (m + 1))
      (((NormedSpace.exp (-(β : ℂ) • A j) * NormedSpace.exp ((β : ℂ) • A i) *
          V i * (V j)ᴴ).trace.re +
        (NormedSpace.exp (-(β : ℂ) • A i) * NormedSpace.exp ((β : ℂ) • A j) *
          V j * (V i)ᴴ).trace.re) -
        ((V i * (V j)ᴴ).trace.re + (V j * (V i)ᴴ).trace.re)) := by
  let f : ℕ → ℝ := fun m ↦ (β ^ m / (m.factorial : ℝ)) * couplingTermA A V i j m
  have h0 : ∑ k ∈ Finset.range 1, f k =
      (V i * (V j)ᴴ).trace.re + (V j * (V i)ᴴ).trace.re := by
    simp [f, couplingTermA_def]
  change HasSum (fun m ↦ f (m + 1)) _
  rw [← h0, hasSum_nat_add_iff 1, sub_add_cancel]
  exact hasSum_couplingTermA_full A V β i j

/-- Summability of the series `\sum_{m=1}^\infty \frac{\beta^m}{m!} \widehat{\mathcal{A}}_m`. -/
theorem summable_couplingTermA_series (A V : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (β : ℝ) (i j : Fin N) :
    Summable (fun m : ℕ ↦
      (β ^ (m + 1) / ((m + 1).factorial : ℝ)) * couplingTermA A V i j (m + 1)) :=
  (hasSum_couplingTermA_series A V β i j).summable

private theorem frobNorm_unitary_sub_sq {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : X ∈ Matrix.unitaryGroup (Fin d) ℂ) (hY : Y ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    frobNorm (X - Y) ^ 2 = 2 * (d : ℝ) - (X * Yᴴ).trace.re - (Y * Xᴴ).trace.re := by
  have hXX : X * Xᴴ = 1 := hX.2
  have hYY : Y * Yᴴ = 1 := hY.2
  rw [frobNorm_sq_eq_re_trace_mul_conjTranspose, Matrix.conjTranspose_sub, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_sub, hXX, hYY]
  simp only [Matrix.trace_sub, Complex.sub_re, Matrix.trace_one, Fintype.card_fin,
    Complex.natCast_re]
  ring

/-- General pairwise squared Frobenius distance expansion `(D-16-3)` across a skew-Hermitian
exponential step `W k = \exp(\beta A_k) V_k`. -/
theorem frobNorm_exp_skew_mul_sub_sq {A V : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hA : ∀ k, (A k)ᴴ = -A k) (hV : ∀ k, V k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (β : ℝ) (i j : Fin N) :
    frobNorm (NormedSpace.exp ((β : ℂ) • A i) * V i -
        NormedSpace.exp ((β : ℂ) • A j) * V j) ^ 2 =
      frobNorm (V i - V j) ^ 2 -
        ∑' m : ℕ, (β ^ (m + 1) / ((m + 1).factorial : ℝ)) * couplingTermA A V i j (m + 1) := by
  have hskew : ∀ k, ((β : ℂ) • A k)ᴴ = -((β : ℂ) • A k) := fun k ↦ by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, hA k, smul_neg]
  have hW : ∀ k, NormedSpace.exp ((β : ℂ) • A k) * V k ∈ Matrix.unitaryGroup (Fin d) ℂ :=
    fun k ↦ Submonoid.mul_mem _ (exp_mem_unitaryGroup_of_skewHermitian (hskew k)) (hV k)
  have htr : ∀ a b : Fin N,
      ((NormedSpace.exp ((β : ℂ) • A a) * V a) *
        (NormedSpace.exp ((β : ℂ) • A b) * V b)ᴴ).trace =
      (NormedSpace.exp (-(β : ℂ) • A b) * NormedSpace.exp ((β : ℂ) • A a) *
        V a * (V b)ᴴ).trace := fun a b ↦ by
    rw [Matrix.conjTranspose_mul, ← Matrix.exp_conjTranspose, hskew b, ← neg_smul]
    calc (NormedSpace.exp ((β : ℂ) • A a) * V a *
            ((V b)ᴴ * NormedSpace.exp (-(β : ℂ) • A b))).trace
        = ((NormedSpace.exp ((β : ℂ) • A a) * V a * (V b)ᴴ) *
            NormedSpace.exp (-(β : ℂ) • A b)).trace := by simp only [Matrix.mul_assoc]
      _ = (NormedSpace.exp (-(β : ℂ) • A b) *
            (NormedSpace.exp ((β : ℂ) • A a) * V a * (V b)ᴴ)).trace := Matrix.trace_mul_comm _ _
      _ = (NormedSpace.exp (-(β : ℂ) • A b) * NormedSpace.exp ((β : ℂ) • A a) *
            V a * (V b)ᴴ).trace := by simp only [Matrix.mul_assoc]
  rw [frobNorm_unitary_sub_sq (hW i) (hW j), frobNorm_unitary_sub_sq (hV i) (hV j),
    htr i j, htr j i, (hasSum_couplingTermA_series A V β i j).tsum_eq]
  ring

/-- Summability of the homogeneous trace series `\sum_{m=1}^\infty \frac{\beta^m}{m!}
\mathcal{A}_m`. -/
theorem summable_homogTermA_series (U : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (β : ℝ) (i j : Fin N) :
    Summable (fun m : ℕ ↦
      (β ^ (m + 1) / ((m + 1).factorial : ℝ)) * homogTermA U i j (m + 1)) :=
  summable_couplingTermA_series (skewCoupling U) U β i j

/-- Pairwise squared Frobenius distance expansion `(D-9)` for `homogDlmStep`. -/
theorem frobNorm_homogDlmStep_sub_sq_eq {U : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ) (β : ℝ) (i j : Fin N) :
    frobNorm (homogDlmStep β U i - homogDlmStep β U j) ^ 2 =
      frobNorm (U i - U j) ^ 2 -
        ∑' m : ℕ, (β ^ (m + 1) / ((m + 1).factorial : ℝ)) * homogTermA U i j (m + 1) := by
  simp_rw [homogDlmStep_def, homogTermA_def]
  exact frobNorm_exp_skew_mul_sub_sq (conjTranspose_skewCoupling U) hU β i j

end TraceSeriesExpansion

/-! ### Section 5.2: First-Order Estimate (Lemma 5.6) -/

section FirstOrderEstimate

variable {N d : ℕ}

/-- Compact commutator-like trace formula for `couplingTermA A V i j 1`. -/
theorem couplingTermA_one_eq (A V : Fin N → Matrix (Fin d) (Fin d) ℂ) (i j : Fin N) :
    couplingTermA A V i j 1 =
      (((A i - A j) * (V i * (V j)ᴴ - V j * (V i)ᴴ)).trace).re := by
  rw [couplingTermA_def, binomMatrixDiff_one, binomMatrixDiff_one, ← Matrix.trace_add]
  have hid : (A i - A j) * V i * (V j)ᴴ + (A j - A i) * V j * (V i)ᴴ =
      (A i - A j) * (V i * (V j)ᴴ - V j * (V i)ᴴ) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
  rw [hid]

/-- Exact algebraic trace identity `(D-9-1)` for `homogTermA U i j 1`. -/
theorem homogTermA_one_eq {U : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ) (i j : Fin N) :
    homogTermA U i j 1 =
      2 * frobNorm (U i - U j) ^ 2 -
        (2 * (N : ℝ))⁻¹ * ∑ k : Fin N,
          (((U k - U i) * (U k - U i)ᴴ * (U i - U j) * (U i - U j)ᴴ).trace.re +
            ((U k - U j) * (U k - U j)ᴴ * (U i - U j) * (U i - U j)ᴴ).trace.re) := by
  have hN : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.pos.ne'
  have hUi1 : (U i)ᴴ * U i = 1 := (hU i).1
  have hUi2 : U i * (U i)ᴴ = 1 := (hU i).2
  have hUj1 : (U j)ᴴ * U j = 1 := (hU j).1
  have hUj2 : U j * (U j)ᴴ = 1 := (hU j).2
  have hid1 : ((U i)ᴴ - (U j)ᴴ) * (U i * (U j)ᴴ - U j * (U i)ᴴ) =
      ((U i)ᴴ + (U j)ᴴ) * ((U i - U j) * (U i - U j)ᴴ) := by
    rw [Matrix.conjTranspose_sub]
    simp only [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, ← Matrix.mul_assoc,
      hUi1, hUj1, Matrix.one_mul]
    simp only [Matrix.mul_assoc, hUi2, hUj2, Matrix.mul_one]; abel
  have hid2 : (U i * (U j)ᴴ - U j * (U i)ᴴ) * (U i - U j) =
      -((U i - U j) * (U i - U j)ᴴ * (U i + U j)) := by
    rw [Matrix.conjTranspose_sub]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_assoc,
      hUi1, hUj1, hUi2, hUj2, Matrix.mul_one, Matrix.one_mul]; abel
  rw [homogTermA_def, couplingTermA_one_eq, skewCoupling_eq_sum, skewCoupling_eq_sum,
    ← smul_sub, ← Finset.sum_sub_distrib, Matrix.smul_mul, Finset.sum_mul]
  have hsmul : ∀ M : Matrix (Fin d) (Fin d) ℂ,
      ((((2 * (N : ℂ))⁻¹) • M).trace).re = (2 * (N : ℝ))⁻¹ * M.trace.re := fun M ↦ by
    have hc : ((2 * (N : ℂ))⁻¹) • M = ((2 * (N : ℝ))⁻¹ : ℝ) • M := by
      ext a b; simp [Complex.real_smul]
    rw [hc, Matrix.trace_smul, Complex.smul_re, smul_eq_mul]
  rw [hsmul, Matrix.trace_sum, Complex.re_sum]
  have hterm : ∀ k : Fin N,
      (((U k * (U i)ᴴ - U i * (U k)ᴴ - (U k * (U j)ᴴ - U j * (U k)ᴴ)) *
        (U i * (U j)ᴴ - U j * (U i)ᴴ)).trace).re =
      4 * frobNorm (U i - U j) ^ 2 -
        (((U k - U i) * (U k - U i)ᴴ * (U i - U j) * (U i - U j)ᴴ).trace.re +
          ((U k - U j) * (U k - U j)ᴴ * (U i - U j) * (U i - U j)ᴴ).trace.re) := fun k ↦ by
    have hUk2 : U k * (U k)ᴴ = 1 := (hU k).2
    have hsplit : U k * (U i)ᴴ - U i * (U k)ᴴ - (U k * (U j)ᴴ - U j * (U k)ᴴ) =
        U k * ((U i)ᴴ - (U j)ᴴ) - (U i - U j) * (U k)ᴴ := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [hsplit, Matrix.sub_mul, Matrix.trace_sub]
    have ht1 : (U k * ((U i)ᴴ - (U j)ᴴ) * (U i * (U j)ᴴ - U j * (U i)ᴴ)).trace =
        ((U k * (U i)ᴴ + U k * (U j)ᴴ) * ((U i - U j) * (U i - U j)ᴴ)).trace := by
      rw [Matrix.mul_assoc (U k), hid1, ← Matrix.mul_assoc (U k), Matrix.mul_add]
    have ht2 : ((U i - U j) * (U k)ᴴ * (U i * (U j)ᴴ - U j * (U i)ᴴ)).trace =
        -(((U i * (U k)ᴴ + U j * (U k)ᴴ) * ((U i - U j) * (U i - U j)ᴴ)).trace) := by
      rw [Matrix.mul_assoc (U i - U j), Matrix.trace_mul_comm (U i - U j),
        Matrix.mul_assoc (U k)ᴴ, hid2, Matrix.mul_neg, Matrix.trace_neg,
        Matrix.trace_mul_comm (U k)ᴴ]
      congr 1; rw [Matrix.mul_assoc, Matrix.add_mul]; exact Matrix.trace_mul_comm _ _
    rw [ht1, ht2, sub_neg_eq_add, ← Matrix.trace_add, ← Matrix.add_mul]
    have hfour : U k * (U i)ᴴ + U k * (U j)ᴴ + (U i * (U k)ᴴ + U j * (U k)ᴴ) =
        (4 : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
          ((U k - U i) * (U k - U i)ᴴ + (U k - U j) * (U k - U j)ᴴ) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_sub]
      simp only [Matrix.sub_mul, Matrix.mul_sub, hUk2, hUi2, hUj2]
      ext a b; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      by_cases hab : a = b <;> simp [hab] <;> ring
    rw [hfour, Matrix.sub_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul,
      Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul, Complex.sub_re, Complex.add_re]
    have h4re : (((4 : ℂ) • ((U i - U j) * (U i - U j)ᴴ).trace)).re =
        4 * frobNorm (U i - U j) ^ 2 := by
      rw [frobNorm_sq_eq_re_trace_mul_conjTranspose, smul_eq_mul, Complex.mul_re]; norm_num
    rw [h4re]; simp only [Matrix.mul_assoc]
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hN]; ring

private theorem trace_re_mul_conjTranspose_eq_frobNorm_sq (X Y : Matrix (Fin d) (Fin d) ℂ) :
    (X * Xᴴ * Y * Yᴴ).trace.re = frobNorm (Xᴴ * Y) ^ 2 := by
  rw [frobNorm_sq_eq_re_trace_conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm _ Yᴴ]
  simp only [Matrix.mul_assoc]

/-- **Lemma 5.6(i)**: operator-norm lower bound on `\mathcal{A}_1`. -/
theorem homogTermA_one_ge_opNorm [NeZero N] {U : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ) (i j : Fin N) :
    2 * frobNorm (U i - U j) ^ 2 -
        Real.sqrt d *
          ((Finset.univ : Finset (Fin N × Fin N)).sup' ⟨(0, 0), Finset.mem_univ _⟩
            (fun p ↦ opNorm (U p.1 - U p.2) ^ 2)) *
          frobNorm (U i - U j) ^ 2 ≤
      homogTermA U i j 1 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  let M : ℝ := (Finset.univ : Finset (Fin N × Fin N)).sup' ⟨(0, 0), Finset.mem_univ _⟩
    (fun p ↦ opNorm (U p.1 - U p.2) ^ 2)
  have hpair : ∀ a b : Fin N,
      ((U a - U b) * (U a - U b)ᴴ * (U i - U j) * (U i - U j)ᴴ).trace.re ≤
        Real.sqrt d * M * frobNorm (U i - U j) ^ 2 := fun a b ↦ by
    rw [trace_re_mul_conjTranspose_eq_frobNorm_sq]
    cases d with
    | zero =>
      have hz : (U i - U j) = 0 := Matrix.ext fun r ↦ r.elim0
      simp [hz]
    | succ m =>
      have hd1 : (1 : ℝ) ≤ Real.sqrt (m + 1 : ℕ) :=
        Real.sqrt_one ▸ Real.sqrt_le_sqrt (by exact_mod_cast Nat.succ_pos m)
      have hop : frobNorm ((U a - U b)ᴴ * (U i - U j)) ^ 2 ≤
          opNorm (U a - U b) ^ 2 * frobNorm (U i - U j) ^ 2 := by
        have h1 := frobNorm_mul_le_opNorm_mul_frobNorm (U a - U b)ᴴ (U i - U j)
        rw [opNorm_conjTranspose] at h1
        exact ((sq_le_sq₀ (frobNorm_nonneg _)
          (mul_nonneg (opNorm_nonneg _) (frobNorm_nonneg _))).mpr h1).trans_eq (mul_pow _ _ 2)
      have hM : opNorm (U a - U b) ^ 2 ≤ M :=
        Finset.le_sup' (fun p : Fin N × Fin N ↦ opNorm (U p.1 - U p.2) ^ 2)
          (Finset.mem_univ (a, b))
      calc frobNorm ((U a - U b)ᴴ * (U i - U j)) ^ 2
          ≤ M * frobNorm (U i - U j) ^ 2 :=
            hop.trans (mul_le_mul_of_nonneg_right hM (sq_nonneg _))
        _ = 1 * (M * frobNorm (U i - U j) ^ 2) := (one_mul _).symm
        _ ≤ Real.sqrt (m + 1 : ℕ) * M * frobNorm (U i - U j) ^ 2 := by
            rw [mul_assoc]
            exact mul_le_mul_of_nonneg_right hd1 (mul_nonneg ((sq_nonneg _).trans hM) (sq_nonneg _))
  rw [homogTermA_one_eq hU i j]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ add_le_add (hpair k i) (hpair k j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ (2 * (N : ℝ))⁻¹)
  have hcancel : (2 * (N : ℝ))⁻¹ * ((N : ℝ) * (Real.sqrt d * M * frobNorm (U i - U j) ^ 2 +
      Real.sqrt d * M * frobNorm (U i - U j) ^ 2)) =
      Real.sqrt d * M * frobNorm (U i - U j) ^ 2 := by field_simp [hN.ne']; ring
  linarith

/-- **Lemma 5.6(ii)**: Frobenius ensemble-diameter lower bound on
`\mathcal{A}_1`. -/
theorem homogTermA_one_ge_ensembleDiam {U : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ) (i j : Fin N) :
    (2 - ensembleDiam U ^ 2) * frobNorm (U i - U j) ^ 2 ≤ homogTermA U i j 1 := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr i.pos
  have hpair : ∀ a b : Fin N,
      ((U a - U b) * (U a - U b)ᴴ * (U i - U j) * (U i - U j)ᴴ).trace.re ≤
        ensembleDiam U ^ 2 * frobNorm (U i - U j) ^ 2 := fun a b ↦ by
    rw [trace_re_mul_conjTranspose_eq_frobNorm_sq]
    have h1 : frobNorm ((U a - U b)ᴴ * (U i - U j)) ≤ ensembleDiam U * frobNorm (U i - U j) :=
      (frobNorm_mul_le _ _).trans ((by rw [frobNorm_conjTranspose] :
        frobNorm (U a - U b)ᴴ * frobNorm (U i - U j) =
          frobNorm (U a - U b) * frobNorm (U i - U j)).trans_le
        (mul_le_mul_of_nonneg_right (frobNorm_sub_le_ensembleDiam U a b) (frobNorm_nonneg _)))
    exact ((sq_le_sq₀ (frobNorm_nonneg _)
      (mul_nonneg (ensembleDiam_nonneg U) (frobNorm_nonneg _))).mpr h1).trans_eq (mul_pow _ _ 2)
  rw [homogTermA_one_eq hU i j]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ add_le_add (hpair k i) (hpair k j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ (2 * (N : ℝ))⁻¹)
  have hcancel : (2 * (N : ℝ))⁻¹ * ((N : ℝ) * (ensembleDiam U ^ 2 * frobNorm (U i - U j) ^ 2 +
      ensembleDiam U ^ 2 * frobNorm (U i - U j) ^ 2)) =
      ensembleDiam U ^ 2 * frobNorm (U i - U j) ^ 2 := by field_simp [hN.ne']; ring
  linarith

end FirstOrderEstimate

/-! ### Section 5.2: Higher-Order Estimate (Lemma 5.7, and `(D-16-4)`) -/

section HigherOrderEstimate

variable {N d : ℕ}

/-- Pascal-cycled trace identity `(D-10)` for `couplingTermA A V i j (m + 1)`. -/
theorem couplingTermA_succ_eq (A V : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (i j : Fin N) (m : ℕ) :
    couplingTermA A V i j (m + 1) =
      (((A i - A j) * ∑ l ∈ Finset.range (m + 1),
        ((Nat.choose m l : ℂ) * (-1 : ℂ) ^ l) •
          ((A i) ^ (m - l) * V i * (V j)ᴴ * (A j) ^ l -
            (A j) ^ (m - l) * V j * (V i)ᴴ * (A i) ^ l)).trace).re := by
  have hhalf : ∀ a b : Fin N,
      (binomMatrixDiff (A b) (A a) (m + 1) * V a * (V b)ᴴ).trace =
      ((A a - A b) * ∑ l ∈ Finset.range (m + 1),
        ((Nat.choose m l : ℂ) * (-1 : ℂ) ^ l) •
          ((A a) ^ (m - l) * V a * (V b)ᴴ * (A b) ^ l)).trace := fun a b ↦ by
    rw [binomMatrixDiff_succ, Finset.sum_mul, Finset.sum_mul, Matrix.trace_sum,
      Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul]
    rw [show (-A b) ^ l = (-1 : ℂ) ^ l • (A b) ^ l from neg_one_smul ℂ (A b) ▸ smul_pow _ _ _]
    simp only [Matrix.smul_mul, smul_smul, Matrix.trace_smul]
    congr 1
    calc ((A b) ^ l * (A a - A b) * (A a) ^ (m - l) * V a * (V b)ᴴ).trace
        = ((A b) ^ l * ((A a - A b) * ((A a) ^ (m - l) * V a * (V b)ᴴ))).trace := by
            simp only [Matrix.mul_assoc]
      _ = ((A a - A b) * ((A a) ^ (m - l) * V a * (V b)ᴴ) * (A b) ^ l).trace :=
            Matrix.trace_mul_comm _ _
      _ = ((A a - A b) * ((A a) ^ (m - l) * V a * (V b)ᴴ * (A b) ^ l)).trace := by
            simp only [Matrix.mul_assoc]
  rw [couplingTermA_def, hhalf i j, hhalf j i]
  have hsub : A j - A i = -(A i - A j) := (neg_sub _ _).symm
  rw [hsub, Matrix.neg_mul, Matrix.trace_neg, ← sub_eq_add_neg, ← Matrix.trace_sub,
    ← Matrix.mul_sub, ← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]

private theorem opNorm_pow_le_one' {X : Matrix (Fin d) (Fin d) ℂ} (hX : opNorm X ≤ 1) (r : ℕ) :
    opNorm (X ^ r) ≤ 1 := by
  induction r with
  | zero => rw [pow_zero]; exact opNorm_unitary_le_one (Submonoid.one_mem _)
  | succ k ih =>
    rw [pow_succ]
    exact (opNorm_mul_le _ _).trans ((mul_le_of_le_one_left (opNorm_nonneg _) ih).trans hX)

private theorem frobNorm_pow_sub_le {X Y : Matrix (Fin d) (Fin d) ℂ}
    (hX : opNorm X ≤ 1) (hY : opNorm Y ≤ 1) (r : ℕ) :
    frobNorm (X ^ r - Y ^ r) ≤ (r : ℝ) * frobNorm (X - Y) := by
  induction r with
  | zero => simp
  | succ k ih =>
    have hid : X ^ (k + 1) - Y ^ (k + 1) = (X ^ k - Y ^ k) * X + Y ^ k * (X - Y) := by
      rw [pow_succ, pow_succ, Matrix.sub_mul, Matrix.mul_sub, sub_add_sub_cancel]
    rw [hid, Nat.cast_succ, add_mul, one_mul]
    have h1 := (frobNorm_mul_le_frobNorm_mul_opNorm (X ^ k - Y ^ k) X).trans
      ((mul_le_of_le_one_right (frobNorm_nonneg _) hX).trans ih)
    have h2 := (frobNorm_mul_le_opNorm_mul_frobNorm (Y ^ k) (X - Y)).trans
      (mul_le_of_le_one_left (frobNorm_nonneg _) (opNorm_pow_le_one' hY k))
    exact (frobNorm_add_le _ _).trans (add_le_add h1 h2)

/-- General higher-order trace bound (`(D-10)` / `(D-16-4)`) for operator-norm contractions `A`
and unitary matrices `V`. -/
theorem abs_couplingTermA_succ_le {A V : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hA : ∀ k, opNorm (A k) ≤ 1) (hV : ∀ k, V k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (i j : Fin N) (m : ℕ) :
    |couplingTermA A V i j (m + 1)| ≤
      (2 : ℝ) ^ m * frobNorm (A i - A j) *
        ((m : ℝ) * frobNorm (A i - A j) + 2 * frobNorm (V i - V j)) := by
  rw [couplingTermA_succ_eq]
  let P := V i * (V j)ᴴ
  let Q := V j * (V i)ᴴ
  have hVj_star : (V j)ᴴ ∈ Matrix.unitaryGroup (Fin d) ℂ := Matrix.mem_unitaryGroup_iff.mpr
    (by rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]; exact (hV j).1)
  have hVi_star : (V i)ᴴ ∈ Matrix.unitaryGroup (Fin d) ℂ := Matrix.mem_unitaryGroup_iff.mpr
    (by rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]; exact (hV i).1)
  have hP_op : opNorm P ≤ 1 := opNorm_unitary_le_one (Submonoid.mul_mem _ (hV i) hVj_star)
  have hQ_op : opNorm Q ≤ 1 := opNorm_unitary_le_one (Submonoid.mul_mem _ (hV j) hVi_star)
  let F : ℕ → Matrix (Fin d) (Fin d) ℂ := fun l ↦
    ((Nat.choose m l : ℂ) * (-1 : ℂ) ^ l) •
      ((A i) ^ (m - l) * V i * (V j)ᴴ * (A j) ^ l -
        (A j) ^ (m - l) * V j * (V i)ᴴ * (A i) ^ l)
  have hterm : ∀ l ∈ Finset.range (m + 1),
      frobNorm (F l) ≤ (Nat.choose m l : ℝ) *
        ((m : ℝ) * frobNorm (A i - A j) + 2 * frobNorm (V i - V j)) := fun l hl ↦ by
    have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    dsimp only [F]
    rw [frobNorm_smul, norm_mul, Complex.norm_natCast, norm_pow, norm_neg, norm_one, one_pow,
      mul_one]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hdecomp : (A i) ^ (m - l) * V i * (V j)ᴴ * (A j) ^ l -
        (A j) ^ (m - l) * V j * (V i)ᴴ * (A i) ^ l =
        ((A i) ^ (m - l) - (A j) ^ (m - l)) * P * (A j) ^ l +
          ((A j) ^ (m - l) * (P - Q) * (A j) ^ l +
            (A j) ^ (m - l) * Q * ((A j) ^ l - (A i) ^ l)) := by
      simp only [P, Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel
    rw [hdecomp]
    have hb1 : frobNorm (((A i) ^ (m - l) - (A j) ^ (m - l)) * P * (A j) ^ l) ≤
        ((m - l : ℕ) : ℝ) * frobNorm (A i - A j) := by
      calc frobNorm (((A i) ^ (m - l) - (A j) ^ (m - l)) * P * (A j) ^ l)
          ≤ frobNorm (((A i) ^ (m - l) - (A j) ^ (m - l)) * P) :=
            (frobNorm_mul_le_frobNorm_mul_opNorm _ _).trans
              (mul_le_of_le_one_right (frobNorm_nonneg _) (opNorm_pow_le_one' (hA j) l))
        _ ≤ frobNorm ((A i) ^ (m - l) - (A j) ^ (m - l)) :=
            (frobNorm_mul_le_frobNorm_mul_opNorm _ _).trans
              (mul_le_of_le_one_right (frobNorm_nonneg _) hP_op)
        _ ≤ ((m - l : ℕ) : ℝ) * frobNorm (A i - A j) :=
            frobNorm_pow_sub_le (hA i) (hA j) (m - l)
    have hb2 : frobNorm ((A j) ^ (m - l) * (P - Q) * (A j) ^ l) ≤
        2 * frobNorm (V i - V j) := by
      calc frobNorm ((A j) ^ (m - l) * (P - Q) * (A j) ^ l)
          ≤ frobNorm ((A j) ^ (m - l) * (P - Q)) :=
            (frobNorm_mul_le_frobNorm_mul_opNorm _ _).trans
              (mul_le_of_le_one_right (frobNorm_nonneg _) (opNorm_pow_le_one' (hA j) l))
        _ ≤ frobNorm (P - Q) :=
            (frobNorm_mul_le_opNorm_mul_frobNorm _ _).trans
              (mul_le_of_le_one_left (frobNorm_nonneg _) (opNorm_pow_le_one' (hA j) (m - l)))
        _ ≤ 2 * frobNorm (V i - V j) := frobNorm_unitary_comm_sub_le hV i j
    have hb3 : frobNorm ((A j) ^ (m - l) * Q * ((A j) ^ l - (A i) ^ l)) ≤
        (l : ℝ) * frobNorm (A i - A j) := by
      calc frobNorm ((A j) ^ (m - l) * Q * ((A j) ^ l - (A i) ^ l))
          ≤ frobNorm (Q * ((A j) ^ l - (A i) ^ l)) := by
            rw [Matrix.mul_assoc]
            exact (frobNorm_mul_le_opNorm_mul_frobNorm _ _).trans
              (mul_le_of_le_one_left (frobNorm_nonneg _) (opNorm_pow_le_one' (hA j) (m - l)))
        _ ≤ frobNorm ((A j) ^ l - (A i) ^ l) :=
            (frobNorm_mul_le_opNorm_mul_frobNorm _ _).trans
              (mul_le_of_le_one_left (frobNorm_nonneg _) hQ_op)
        _ ≤ (l : ℝ) * frobNorm (A i - A j) :=
            (frobNorm_pow_sub_le (hA j) (hA i) l).trans_eq (by rw [frobNorm_sub_rev])
    have hcast : ((m - l : ℕ) : ℝ) + (l : ℝ) = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hlm
    have htri1 := frobNorm_add_le (((A i) ^ (m - l) - (A j) ^ (m - l)) * P * (A j) ^ l)
      ((A j) ^ (m - l) * (P - Q) * (A j) ^ l + (A j) ^ (m - l) * Q * ((A j) ^ l - (A i) ^ l))
    have htri2 := frobNorm_add_le ((A j) ^ (m - l) * (P - Q) * (A j) ^ l)
      ((A j) ^ (m - l) * Q * ((A j) ^ l - (A i) ^ l))
    linarith [show ((m - l : ℕ) : ℝ) * frobNorm (A i - A j) + (l : ℝ) * frobNorm (A i - A j) =
      (m : ℝ) * frobNorm (A i - A j) by rw [← add_mul, hcast]]
  have hsum : frobNorm (∑ l ∈ Finset.range (m + 1), F l) ≤
      (2 : ℝ) ^ m * ((m : ℝ) * frobNorm (A i - A j) + 2 * frobNorm (V i - V j)) := by
    calc frobNorm (∑ l ∈ Finset.range (m + 1), F l)
        ≤ ∑ l ∈ Finset.range (m + 1), (Nat.choose m l : ℝ) *
            ((m : ℝ) * frobNorm (A i - A j) + 2 * frobNorm (V i - V j)) :=
          (frobNorm_sum_le _ _).trans (Finset.sum_le_sum hterm)
      _ = (2 : ℝ) ^ m * ((m : ℝ) * frobNorm (A i - A j) + 2 * frobNorm (V i - V j)) := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
  calc |(((A i - A j) * ∑ l ∈ Finset.range (m + 1), F l).trace).re|
      ≤ frobNorm (A i - A j) * frobNorm (∑ l ∈ Finset.range (m + 1), F l) :=
        (Complex.abs_re_le_norm _).trans (norm_trace_mul_le_frobNorm _ _)
    _ ≤ frobNorm (A i - A j) *
          ((2 : ℝ) ^ m * ((m : ℝ) * frobNorm (A i - A j) + 2 * frobNorm (V i - V j))) :=
        mul_le_mul_of_nonneg_left hsum (frobNorm_nonneg _)
    _ = (2 : ℝ) ^ m * frobNorm (A i - A j) *
          ((m : ℝ) * frobNorm (A i - A j) + 2 * frobNorm (V i - V j)) := by ring

/-- Ensemble-diameter higher-order bound `(D-16-4)` for `couplingTermA (skewCoupling U) V`. -/
theorem abs_couplingTermA_skewCoupling_succ_le {U V : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hV : ∀ k, V k ∈ Matrix.unitaryGroup (Fin d) ℂ) (i j : Fin N) (m : ℕ) :
    |couplingTermA (skewCoupling U) V i j (m + 1)| ≤
      (2 : ℝ) ^ m * ensembleDiam U * ((m : ℝ) * ensembleDiam U + 2 * ensembleDiam V) := by
  have hΔ : frobNorm (skewCoupling U i - skewCoupling U j) ≤ ensembleDiam U :=
    (frobNorm_skewCoupling_sub_le hU i j).trans (frobNorm_sub_le_ensembleDiam U i j)
  have hVij : frobNorm (V i - V j) ≤ ensembleDiam V := frobNorm_sub_le_ensembleDiam V i j
  have h1 : (2 : ℝ) ^ m * frobNorm (skewCoupling U i - skewCoupling U j) ≤
      (2 : ℝ) ^ m * ensembleDiam U := mul_le_mul_of_nonneg_left hΔ (by positivity)
  have h2 : (m : ℝ) * frobNorm (skewCoupling U i - skewCoupling U j) + 2 * frobNorm (V i - V j) ≤
      (m : ℝ) * ensembleDiam U + 2 * ensembleDiam V :=
    add_le_add (mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg m))
      (mul_le_mul_of_nonneg_left hVij zero_le_two)
  refine (abs_couplingTermA_succ_le (opNorm_skewCoupling_le_one hU) hV i j m).trans ?_
  exact mul_le_mul h1 h2 (add_nonneg (mul_nonneg (Nat.cast_nonneg m) (frobNorm_nonneg _))
    (mul_nonneg zero_le_two (frobNorm_nonneg _)))
    (mul_nonneg (by positivity) (ensembleDiam_nonneg U))

/-- **Lemma 5.7**: for `m ≥ 2`,
`|\mathcal{A}_m| ≤ (m + 1) 2^{m - 1} ‖U_i - U_j‖_F^2`. -/
theorem abs_homogTermA_le {U : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ) (i j : Fin N) {m : ℕ} (hm : 2 ≤ m) :
    |homogTermA U i j m| ≤ ((m : ℝ) + 1) * (2 : ℝ) ^ (m - 1) * frobNorm (U i - U j) ^ 2 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [homogTermA_def, show k + 2 = (k + 1) + 1 by omega]
  have hΔ := frobNorm_skewCoupling_sub_le hU i j
  have h1 : (2 : ℝ) ^ (k + 1) * frobNorm (skewCoupling U i - skewCoupling U j) ≤
      (2 : ℝ) ^ (k + 1) * frobNorm (U i - U j) := mul_le_mul_of_nonneg_left hΔ (by positivity)
  have h2 : ((k + 1 : ℕ) : ℝ) * frobNorm (skewCoupling U i - skewCoupling U j) +
      2 * frobNorm (U i - U j) ≤
      ((k + 1 : ℕ) : ℝ) * frobNorm (U i - U j) + 2 * frobNorm (U i - U j) :=
    add_le_add (mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg _)) le_rfl
  calc |couplingTermA (skewCoupling U) U i j ((k + 1) + 1)|
      ≤ (2 : ℝ) ^ (k + 1) * frobNorm (U i - U j) *
          (((k + 1 : ℕ) : ℝ) * frobNorm (U i - U j) + 2 * frobNorm (U i - U j)) :=
        (abs_couplingTermA_succ_le (opNorm_skewCoupling_le_one hU) hU i j (k + 1)).trans
          (mul_le_mul h1 h2 (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (frobNorm_nonneg _))
            (mul_nonneg zero_le_two (frobNorm_nonneg _)))
            (mul_nonneg (by positivity) (frobNorm_nonneg _)))
    _ = (((k + 2 : ℕ) : ℝ) + 1) * (2 : ℝ) ^ ((k + 2) - 1) * frobNorm (U i - U j) ^ 2 := by
        rw [show (k + 2) - 1 = k + 1 by omega]; push_cast; ring

end HigherOrderEstimate

/-! ### Section 5.2: `(D-12)` Contraction and Aggregation (Theorem 5.8) -/

section CompleteAggregation

variable {N d : ℕ}

private theorem summable_and_tsum_coupling_tail_le {x y β : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hβ : 0 ≤ β) :
    Summable (fun m : ℕ ↦ (β ^ (m + 2) / ((m + 2).factorial : ℝ)) *
        ((2 : ℝ) ^ (m + 1) * x * (((m + 1 : ℕ) : ℝ) * x + 2 * y))) ∧
      ∑' m : ℕ, (β ^ (m + 2) / ((m + 2).factorial : ℝ)) *
        ((2 : ℝ) ^ (m + 1) * x * (((m + 1 : ℕ) : ℝ) * x + 2 * y)) ≤
        β * (2 - lambdaFn β) * (x ^ 2 + x * y) := by
  let g : ℕ → ℝ := fun m ↦ (β ^ (m + 2) / ((m + 2).factorial : ℝ)) *
    ((2 : ℝ) ^ (m + 1) * x * (((m + 1 : ℕ) : ℝ) * x + 2 * y))
  let B : ℝ := x ^ 2 + x * y
  have hg_nonneg : ∀ m : ℕ, 0 ≤ g m := fun m ↦ by dsimp only [g]; positivity
  have hg_le : ∀ m : ℕ, g m ≤
      (β * B) * ((2 * β) ^ (m + 1) * ((m + 3 : ℝ) / ((m + 2).factorial : ℝ))) := fun m ↦ by
    dsimp only [g, B]
    have hcoeff : x * (((m + 1 : ℕ) : ℝ) * x + 2 * y) ≤ (m + 3 : ℝ) * (x ^ 2 + x * y) := by
      have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      push_cast; nlinarith [sq_nonneg x, mul_nonneg hx hy]
    calc (β ^ (m + 2) / ((m + 2).factorial : ℝ)) *
          ((2 : ℝ) ^ (m + 1) * x * (((m + 1 : ℕ) : ℝ) * x + 2 * y))
        = (β ^ (m + 2) * (2 : ℝ) ^ (m + 1) / ((m + 2).factorial : ℝ)) *
            (x * (((m + 1 : ℕ) : ℝ) * x + 2 * y)) := by ring
      _ ≤ (β ^ (m + 2) * (2 : ℝ) ^ (m + 1) / ((m + 2).factorial : ℝ)) *
            ((m + 3 : ℝ) * (x ^ 2 + x * y)) :=
          mul_le_mul_of_nonneg_left hcoeff (by positivity)
      _ = (β * B) * ((2 * β) ^ (m + 1) * ((m + 3 : ℝ) / ((m + 2).factorial : ℝ))) := by
          dsimp only [B]; rw [pow_succ' β (m + 1), mul_pow]; ring
  have hdom := (summable_lambdaFn_series β).mul_left (β * B)
  have hg_sum : Summable g := Summable.of_nonneg_of_le hg_nonneg hg_le hdom
  have htsum := hg_sum.tsum_le_tsum hg_le hdom
  have hlam : ∑' m : ℕ, (2 * β) ^ (m + 1) * ((m + 3 : ℝ) / ((m + 2).factorial : ℝ)) =
      2 - lambdaFn β := by linarith [two_sub_tsum_eq_lambdaFn β]
  rw [tsum_mul_left, hlam] at htsum
  exact ⟨hg_sum, htsum.trans_eq (by dsimp only [B]; ring)⟩

/-- General series upper bound `(D-16-7)` on `‖\exp(\beta A_i) V_i - \exp(\beta A_j) V_j‖_F^2` for
skew-Hermitian contractions `A` and unitary matrices `V`. -/
theorem frobNorm_exp_skew_mul_sub_sq_le_tsum {A V : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hA : ∀ k, (A k)ᴴ = -A k) (hA_op : ∀ k, opNorm (A k) ≤ 1)
    (hV : ∀ k, V k ∈ Matrix.unitaryGroup (Fin d) ℂ) {β : ℝ} (hβ : 0 ≤ β) (i j : Fin N) :
    frobNorm (NormedSpace.exp ((β : ℂ) • A i) * V i -
        NormedSpace.exp ((β : ℂ) • A j) * V j) ^ 2 ≤
      frobNorm (V i - V j) ^ 2 - β * couplingTermA A V i j 1 +
        ∑' m : ℕ, (β ^ (m + 2) / ((m + 2).factorial : ℝ)) *
          ((2 : ℝ) ^ (m + 1) * frobNorm (A i - A j) *
            (((m + 1 : ℕ) : ℝ) * frobNorm (A i - A j) + 2 * frobNorm (V i - V j))) := by
  rw [frobNorm_exp_skew_mul_sub_sq hA hV β i j]
  have hsum1 := summable_couplingTermA_series A V β i j
  rw [hsum1.tsum_eq_zero_add]
  simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
  have hg_sum := (summable_and_tsum_coupling_tail_le
    (frobNorm_nonneg (A i - A j)) (frobNorm_nonneg (V i - V j)) hβ).1
  have htail_sum : Summable (fun m : ℕ ↦
      -((β ^ (m + 2) / ((m + 2).factorial : ℝ)) * couplingTermA A V i j (m + 2))) :=
    ((_root_.summable_nat_add_iff 1).mpr hsum1).neg
  have hle_tsum := htail_sum.tsum_le_tsum (fun m ↦
    (neg_le_abs _).trans ((by rw [abs_mul, abs_of_nonneg (by positivity)] :
      |((β ^ (m + 2) / ((m + 2).factorial : ℝ)) * couplingTermA A V i j (m + 2))| =
        (β ^ (m + 2) / ((m + 2).factorial : ℝ)) * |couplingTermA A V i j (m + 2)|).trans_le
      (mul_le_mul_of_nonneg_left (abs_couplingTermA_succ_le hA_op hV i j (m + 1))
        (by positivity)))) hg_sum
  rw [tsum_neg] at hle_tsum
  linarith

/-- Closed-form general coupling-step bound bounding the higher-order tail via `2 - lambdaFn β`. -/
theorem frobNorm_exp_skew_mul_sub_sq_le {A V : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hA : ∀ k, (A k)ᴴ = -A k) (hA_op : ∀ k, opNorm (A k) ≤ 1)
    (hV : ∀ k, V k ∈ Matrix.unitaryGroup (Fin d) ℂ) {β : ℝ} (hβ : 0 ≤ β) (i j : Fin N) :
    frobNorm (NormedSpace.exp ((β : ℂ) • A i) * V i -
        NormedSpace.exp ((β : ℂ) • A j) * V j) ^ 2 ≤
      frobNorm (V i - V j) ^ 2 - β * couplingTermA A V i j 1 +
        β * (2 - lambdaFn β) *
          (frobNorm (A i - A j) ^ 2 + frobNorm (A i - A j) * frobNorm (V i - V j)) :=
  (frobNorm_exp_skew_mul_sub_sq_le_tsum hA hA_op hV hβ i j).trans
    (add_le_add le_rfl (summable_and_tsum_coupling_tail_le
      (frobNorm_nonneg (A i - A j)) (frobNorm_nonneg (V i - V j)) hβ).2)

/-- One-step pairwise squared Frobenius estimate `(D-12)` / `(D-12-2)` for `homogDlmStep`. -/
theorem frobNorm_homogDlmStep_sub_sq_le {U : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ) {β : ℝ} (hβ : 0 ≤ β) (i j : Fin N) :
    frobNorm (homogDlmStep β U i - homogDlmStep β U j) ^ 2 ≤
      (1 - β * (lambdaFn β - ensembleDiam U ^ 2)) * frobNorm (U i - U j) ^ 2 := by
  have hstep := frobNorm_exp_skew_mul_sub_sq_le_tsum (conjTranspose_skewCoupling U)
    (opNorm_skewCoupling_le_one hU) hU hβ i j
  simp only [← homogDlmStep_def, ← homogTermA_def] at hstep
  have hg_sum := (summable_and_tsum_coupling_tail_le
    (frobNorm_nonneg (skewCoupling U i - skewCoupling U j)) (frobNorm_nonneg (U i - U j)) hβ).1
  let h : ℕ → ℝ := fun m ↦ (β * frobNorm (U i - U j) ^ 2) *
    ((2 * β) ^ (m + 1) * ((m + 3 : ℝ) / ((m + 2).factorial : ℝ)))
  have hΔ := frobNorm_skewCoupling_sub_le hU i j
  have hgh : ∀ m : ℕ, (β ^ (m + 2) / ((m + 2).factorial : ℝ)) *
      ((2 : ℝ) ^ (m + 1) * frobNorm (skewCoupling U i - skewCoupling U j) *
        (((m + 1 : ℕ) : ℝ) * frobNorm (skewCoupling U i - skewCoupling U j) +
          2 * frobNorm (U i - U j))) ≤ h m := fun m ↦ by
    have h1 : (2 : ℝ) ^ (m + 1) * frobNorm (skewCoupling U i - skewCoupling U j) ≤
        (2 : ℝ) ^ (m + 1) * frobNorm (U i - U j) := mul_le_mul_of_nonneg_left hΔ (by positivity)
    have h2 : ((m + 1 : ℕ) : ℝ) * frobNorm (skewCoupling U i - skewCoupling U j) +
        2 * frobNorm (U i - U j) ≤
        ((m + 1 : ℕ) : ℝ) * frobNorm (U i - U j) + 2 * frobNorm (U i - U j) :=
      add_le_add (mul_le_mul_of_nonneg_left hΔ (Nat.cast_nonneg _)) le_rfl
    have hprod := mul_le_mul h1 h2
      (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (frobNorm_nonneg _))
        (mul_nonneg zero_le_two (frobNorm_nonneg _)))
      (mul_nonneg (by positivity) (frobNorm_nonneg _))
    refine (mul_le_mul_of_nonneg_left hprod (by positivity)).trans_eq ?_
    dsimp only [h]; rw [pow_succ' β (m + 1), mul_pow]; push_cast; ring
  have hh_sum : Summable h :=
    (summable_lambdaFn_series β).mul_left (β * frobNorm (U i - U j) ^ 2)
  have htsum := hg_sum.tsum_le_tsum hgh hh_sum
  have hlam : ∑' m : ℕ, (2 * β) ^ (m + 1) * ((m + 3 : ℝ) / ((m + 2).factorial : ℝ)) =
      2 - lambdaFn β := by linarith [two_sub_tsum_eq_lambdaFn β]
  dsimp only [h] at htsum
  rw [tsum_mul_left, hlam] at htsum
  have hA1 := mul_le_mul_of_nonneg_left (homogTermA_one_ge_ensembleDiam hU i j) hβ
  linarith [show frobNorm (U i - U j) ^ 2 - β * ((2 - ensembleDiam U ^ 2) *
      frobNorm (U i - U j) ^ 2) + (β * frobNorm (U i - U j) ^ 2) * (2 - lambdaFn β) =
      (1 - β * (lambdaFn β - ensembleDiam U ^ 2)) * frobNorm (U i - U j) ^ 2 by ring]

/-- One-step `ensembleDiam` contraction for `homogDlmStep`. -/
theorem ensembleDiam_homogDlmStep_le {U : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ k, U k ∈ Matrix.unitaryGroup (Fin d) ℂ) {β : ℝ} (hβ : 0 ≤ β)
    (hc : 0 ≤ 1 - β * (lambdaFn β - ensembleDiam U ^ 2)) :
    ensembleDiam (homogDlmStep β U) ≤
      Real.sqrt (1 - β * (lambdaFn β - ensembleDiam U ^ 2)) * ensembleDiam U := by
  rw [ensembleDiam_def]
  split_ifs with hne
  · rw [Finset.sup'_le_iff]
    rintro ⟨i, j⟩ _
    have hsq : frobNorm (homogDlmStep β U i - homogDlmStep β U j) ^ 2 ≤
        (Real.sqrt (1 - β * (lambdaFn β - ensembleDiam U ^ 2)) * ensembleDiam U) ^ 2 := by
      calc frobNorm (homogDlmStep β U i - homogDlmStep β U j) ^ 2
          ≤ (1 - β * (lambdaFn β - ensembleDiam U ^ 2)) * frobNorm (U i - U j) ^ 2 :=
            frobNorm_homogDlmStep_sub_sq_le hU hβ i j
        _ ≤ (1 - β * (lambdaFn β - ensembleDiam U ^ 2)) * ensembleDiam U ^ 2 :=
            mul_le_mul_of_nonneg_left
              ((sq_le_sq₀ (frobNorm_nonneg _) (ensembleDiam_nonneg U)).mpr
                (frobNorm_sub_le_ensembleDiam U i j)) hc
        _ = (Real.sqrt (1 - β * (lambdaFn β - ensembleDiam U ^ 2)) * ensembleDiam U) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hc]
    exact (sq_le_sq₀ (frobNorm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (ensembleDiam_nonneg U))).mp hsq
  · exact mul_nonneg (Real.sqrt_nonneg _) (ensembleDiam_nonneg U)

/-- Explicit `n`-step exponential decay bound on `ensembleDiam (homogDlmFlow β U₀ n)`. -/
theorem ensembleDiam_homogDlmFlow_le {U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU₀ : ∀ k, U₀ k ∈ Matrix.unitaryGroup (Fin d) ℂ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < betaZero) (hD₀ : ensembleDiam U₀ < Real.sqrt (lambdaFn β)) (n : ℕ) :
    ensembleDiam (homogDlmFlow β U₀ n) ≤
      Real.sqrt (1 - β * (lambdaFn β - ensembleDiam U₀ ^ 2)) ^ n * ensembleDiam U₀ := by
  have hlam : 0 < lambdaFn β := (lambdaFn_pos_iff hβ₀.le).mpr hβ₁
  have hD₀_sq : ensembleDiam U₀ ^ 2 < lambdaFn β :=
    ((sq_lt_sq₀ (ensembleDiam_nonneg U₀) (Real.sqrt_nonneg _)).mpr hD₀).trans_eq
      (Real.sq_sqrt hlam.le)
  let c : ℝ := 1 - β * (lambdaFn β - ensembleDiam U₀ ^ 2)
  have hc_lt_one : c < 1 := by dsimp only [c]; linarith [mul_pos hβ₀ (sub_pos.mpr hD₀_sq)]
  have hγ_le_one : Real.sqrt c ≤ 1 := Real.sqrt_one ▸ Real.sqrt_le_sqrt hc_lt_one.le
  induction n with
  | zero => simp
  | succ k ih =>
    have hDk_le : ensembleDiam (homogDlmFlow β U₀ k) ≤ ensembleDiam U₀ :=
      ih.trans (mul_le_of_le_one_left (ensembleDiam_nonneg U₀)
        (pow_le_one₀ (Real.sqrt_nonneg c) hγ_le_one))
    have hDk_sq : ensembleDiam (homogDlmFlow β U₀ k) ^ 2 ≤ ensembleDiam U₀ ^ 2 :=
      (sq_le_sq₀ (ensembleDiam_nonneg _) (ensembleDiam_nonneg U₀)).mpr hDk_le
    have hck_le : 1 - β * (lambdaFn β - ensembleDiam (homogDlmFlow β U₀ k) ^ 2) ≤ c := by
      dsimp only [c]; linarith [mul_le_mul_of_nonneg_left hDk_sq hβ₀.le]
    have hck_nonneg : 0 ≤ 1 - β * (lambdaFn β - ensembleDiam (homogDlmFlow β U₀ k) ^ 2) := by
      linarith [mul_lambdaFn_lt_one hβ₀.le,
        mul_nonneg hβ₀.le (sq_nonneg (ensembleDiam (homogDlmFlow β U₀ k)))]
    rw [homogDlmFlow_succ, pow_succ', mul_assoc]
    exact (ensembleDiam_homogDlmStep_le (homogDlmFlow_mem_unitaryGroup hU₀ k)
      hβ₀.le hck_nonneg).trans
      (mul_le_mul (Real.sqrt_le_sqrt hck_le) ih (ensembleDiam_nonneg _) (Real.sqrt_nonneg c))

/-- **Theorem 5.8** (`\label{T5.1}`, Complete state aggregation): for `0 < \beta < \beta_0` and
`\mathcal{D}(\mathcal{U}_0) < \sqrt{\Lambda(\beta)}`, the homogeneous DLM trajectory exhibits
complete state aggregation with an explicit exponential decay rate. -/
theorem homogDlmFlow_complete_aggregation {U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU₀ : ∀ k, U₀ k ∈ Matrix.unitaryGroup (Fin d) ℂ) {β : ℝ} (hβ₀ : 0 < β)
    (hβ₁ : β < betaZero) (hD₀ : ensembleDiam U₀ < Real.sqrt (lambdaFn β)) :
    (∃ γ ∈ Set.Ico (0 : ℝ) 1,
      ∀ n : ℕ, ensembleDiam (homogDlmFlow β U₀ n) ≤ γ ^ n * ensembleDiam U₀) ∧
      Tendsto (fun n ↦ ensembleDiam (homogDlmFlow β U₀ n)) atTop (𝓝 0) := by
  have hlam : 0 < lambdaFn β := (lambdaFn_pos_iff hβ₀.le).mpr hβ₁
  have hD₀_sq : ensembleDiam U₀ ^ 2 < lambdaFn β :=
    ((sq_lt_sq₀ (ensembleDiam_nonneg U₀) (Real.sqrt_nonneg _)).mpr hD₀).trans_eq
      (Real.sq_sqrt hlam.le)
  let γ : ℝ := Real.sqrt (1 - β * (lambdaFn β - ensembleDiam U₀ ^ 2))
  have hc_pos : 0 < 1 - β * (lambdaFn β - ensembleDiam U₀ ^ 2) := by
    linarith [mul_lambdaFn_lt_one hβ₀.le, mul_nonneg hβ₀.le (sq_nonneg (ensembleDiam U₀))]
  have hc_lt : 1 - β * (lambdaFn β - ensembleDiam U₀ ^ 2) < 1 := by
    linarith [mul_pos hβ₀ (sub_pos.mpr hD₀_sq)]
  have hγ0 : 0 ≤ γ := Real.sqrt_nonneg _
  have hγ1 : γ < 1 := Real.sqrt_one ▸ Real.sqrt_lt_sqrt hc_pos.le hc_lt
  have hrate := ensembleDiam_homogDlmFlow_le hU₀ hβ₀ hβ₁ hD₀
  refine ⟨⟨γ, ⟨hγ0, hγ1⟩, hrate⟩, ?_⟩
  have hupper : Tendsto (fun n : ℕ ↦ γ ^ n * ensembleDiam U₀) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hγ0 hγ1).mul_const (ensembleDiam U₀)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun n ↦ ensembleDiam_nonneg _) hrate

/-- **Remark 5.9** (`main.tex` lines 1092–1094) for Discrete Model A with zero Hamiltonians. -/
theorem dlmAFlow_zero_complete_aggregation {U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU₀ : ∀ k, U₀ k ∈ Matrix.unitaryGroup (Fin d) ℂ) {κ h : ℝ} (hβ₀ : 0 < κ * h)
    (hβ₁ : κ * h < betaZero) (hD₀ : ensembleDiam U₀ < Real.sqrt (lambdaFn (κ * h))) :
    (∃ γ ∈ Set.Ico (0 : ℝ) 1,
      ∀ n : ℕ, ensembleDiam (dlmAFlow (fun _ ↦ 0) κ h U₀ n) ≤ γ ^ n * ensembleDiam U₀) ∧
      Tendsto (fun n ↦ ensembleDiam (dlmAFlow (fun _ ↦ 0) κ h U₀ n)) atTop (𝓝 0) := by
  simp_rw [dlmAFlow_zero_eq_homog]
  exact homogDlmFlow_complete_aggregation hU₀ hβ₀ hβ₁ hD₀

/-- **Remark 5.9** (`main.tex` lines 1092–1094) for Discrete Model B with zero Hamiltonians. -/
theorem dlmBFlow_zero_complete_aggregation {U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU₀ : ∀ k, U₀ k ∈ Matrix.unitaryGroup (Fin d) ℂ) {κ h : ℝ} (hβ₀ : 0 < κ * h)
    (hβ₁ : κ * h < betaZero) (hD₀ : ensembleDiam U₀ < Real.sqrt (lambdaFn (κ * h))) :
    (∃ γ ∈ Set.Ico (0 : ℝ) 1,
      ∀ n : ℕ, ensembleDiam (dlmBFlow (fun _ ↦ 0) κ h U₀ n) ≤ γ ^ n * ensembleDiam U₀) ∧
      Tendsto (fun n ↦ ensembleDiam (dlmBFlow (fun _ ↦ 0) κ h U₀ n)) atTop (𝓝 0) := by
  simp_rw [dlmBFlow_zero_eq_homog]
  exact homogDlmFlow_complete_aggregation hU₀ hβ₀ hβ₁ hD₀

/-- **Remark 5.9** (`main.tex` lines 1092–1094) for Discrete Model C with zero Hamiltonians. -/
theorem dlmCFlow_zero_complete_aggregation {U₀ : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU₀ : ∀ k, U₀ k ∈ Matrix.unitaryGroup (Fin d) ℂ) {κ h : ℝ} (hβ₀ : 0 < κ * h)
    (hβ₁ : κ * h < betaZero) (hD₀ : ensembleDiam U₀ < Real.sqrt (lambdaFn (κ * h))) :
    (∃ γ ∈ Set.Ico (0 : ℝ) 1,
      ∀ n : ℕ, ensembleDiam (dlmCFlow (fun _ ↦ 0) κ h U₀ n) ≤ γ ^ n * ensembleDiam U₀) ∧
      Tendsto (fun n ↦ ensembleDiam (dlmCFlow (fun _ ↦ 0) κ h U₀ n)) atTop (𝓝 0) := by
  simp_rw [dlmCFlow_zero_eq_homog]
  exact homogDlmFlow_complete_aggregation hU₀ hβ₀ hβ₁ hD₀

/-- Concrete non-degenerate `d = 2, N = 2` witness in `\mathbf{U}(2)` with strictly positive
initial diameter satisfying all hypotheses of `homogDlmFlow_complete_aggregation` at
`\beta = 1 / 4`. -/
theorem exists_homogDlmFlow_aggregation_witness :
    ∃ (U₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (β : ℝ),
      (∀ k, U₀ k ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
        0 < β ∧ β < betaZero ∧ 0 < ensembleDiam U₀ ∧
        ensembleDiam U₀ < Real.sqrt (lambdaFn β) ∧
        Tendsto (fun n ↦ ensembleDiam (homogDlmFlow β U₀ n)) atTop (𝓝 0) := by
  let z : ℂ := ⟨12 / 13, 5 / 13⟩
  let U₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![(1 : Matrix (Fin 2) (Fin 2) ℂ),
    Matrix.of ![![z, 0], ![0, 1]]]
  have hz_unit : z * (starRingEnd ℂ) z = 1 := by
    apply Complex.ext <;> simp [z, Complex.mul_re, Complex.mul_im] <;> norm_num
  have hU₀ : ∀ k, U₀ k ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun k ↦ by
    fin_cases k
    · exact Submonoid.one_mem _
    · rw [Matrix.mem_unitaryGroup_iff]
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [U₀, Matrix.mul_apply, Fin.sum_univ_two, hz_unit]
  have hsub_sq : frobNorm (U₀ 0 - U₀ 1) ^ 2 = 2 / 13 := by
    rw [frobNorm_sq_eq_re_trace_conjTranspose_mul, Matrix.trace, Fin.sum_univ_two]
    simp [U₀, z, Matrix.mul_apply, Fin.sum_univ_two, Complex.mul_re]
    norm_num
  have hpos01 : 0 < frobNorm (U₀ 0 - U₀ 1) := by nlinarith [frobNorm_nonneg (U₀ 0 - U₀ 1)]
  have hD_pos : 0 < ensembleDiam U₀ := hpos01.trans_le (frobNorm_sub_le_ensembleDiam U₀ 0 1)
  have hD_le : ensembleDiam U₀ ≤ frobNorm (U₀ 0 - U₀ 1) := by
    rw [ensembleDiam_le_iff]
    intro a b
    fin_cases a <;> fin_cases b
    · simp [hpos01.le]
    · exact le_rfl
    · rw [frobNorm_sub_rev]; exact le_rfl
    · simp [hpos01.le]
  have hlam_gt : 1 < lambdaFn (1 / 4) := by
    have hexp_half : Real.exp (1 / 2) < 5 / 3 := by
      have hsq : Real.exp (1 / 2) ^ 2 < (5 / 3 : ℝ) ^ 2 := by
        rw [sq, ← Real.exp_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num]
        linarith [Real.exp_one_lt_d9]
      nlinarith [Real.exp_pos (1 / 2)]
    rw [lambdaFn_of_ne_zero (by norm_num), show (2 : ℝ) * (1 / 4) = 1 / 2 by norm_num]
    linarith
  have hD_lt : ensembleDiam U₀ < Real.sqrt (lambdaFn (1 / 4)) := by
    have hsq : ensembleDiam U₀ ^ 2 < Real.sqrt (lambdaFn (1 / 4)) ^ 2 := by
      rw [Real.sq_sqrt (by linarith)]
      nlinarith [ensembleDiam_nonneg U₀]
    exact (sq_lt_sq₀ (ensembleDiam_nonneg U₀) (Real.sqrt_nonneg _)).mp hsq
  exact ⟨U₀, 1 / 4, hU₀, by norm_num, quarter_lt_betaZero, hD_pos, hD_lt,
    (homogDlmFlow_complete_aggregation hU₀ (by norm_num) quarter_lt_betaZero hD_lt).2⟩

end CompleteAggregation

end Papers.arxiv_2110_12366
