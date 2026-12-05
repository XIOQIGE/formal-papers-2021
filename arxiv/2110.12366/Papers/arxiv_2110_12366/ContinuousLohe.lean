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


public import Papers.arxiv_2110_12366.ContinuousFlowProperties
public import Papers.arxiv_2110_12366.HomogeneousMatrix
public import Papers.arxiv_2110_12366.OrbitalStability

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import TauCeti.Analysis.Matrix.Frobenius

/-!
# Continuous Lohe Matrix Model: Proposition 2.3

Formalizes the pairwise and relative-position derivative identities, `sInf` first-exit barrier,
and Proposition 2.3 on homogeneous exponential aggregation and heterogeneous
asymptotic state-locking of the continuous Lohe matrix model `(B-1)`, together with a concrete
`d = 2, N = 2` stationary locked non-vacuity witness, proved under standard Lean axioms.

## Main declarations

- Continuous derivative identities and first-exit barrier: `hasDerivAt_frobNorm_sub_sq_loheSol`,
  `deriv_frobNorm_sub_sq_loheSol_le`, `hasDerivAt_frobNorm_relPos_sq_loheSol`,
  `first_exit_barrier_lt`, `first_exit_barrier_lt_sq`.
- Proposition 2.3 and witness: `ensembleDiam_continuousLohe_le_exp_of_zero`,
  `prop22_homog_diam_tendsto_zero`, `finite_time_entry_continuousLohe`,
  `relPosDist_continuousLohe_contraction`, `prop22_heterog_state_locking`,
  `exists_continuousLohe_prop22_witness`.

## Source correspondence

Corresponds to Section 2.1 of `main.tex` (`arXiv:2110.12366v3`):
- Proposition 2.3 (`\label{P2.2}`, lines 214–233).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2110_12366

open Filter Set Topology
open scoped Matrix ComplexOrder

private lemma frobNorm_sub_le_add' {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) :
    frobNorm (A - B) ≤ frobNorm A + frobNorm B := by
  simpa only [sub_eq_add_neg, frobNorm_neg] using frobNorm_add_le A (-B)

/-! ### Continuous Lohe Derivative Identities and `sInf` First-Exit Barrier -/

section LoheDerivativesAndBarrier

variable {N d : ℕ}

private lemma re_trace_add_conjTranspose (M : Matrix (Fin d) (Fin d) ℂ) :
    (M + Mᴴ).trace.re = 2 * M.trace.re := by
  rw [Matrix.trace_add, Complex.add_re, Matrix.trace_conjTranspose, Complex.star_def,
    Complex.conj_re, two_mul]

private lemma re_trace_skew_eq_zero {S : Matrix (Fin d) (Fin d) ℂ} (hS : Sᴴ = -S) :
    S.trace.re = 0 := by
  have h := congrArg (fun M : Matrix (Fin d) (Fin d) ℂ ↦ M.trace.re) hS
  rw [Matrix.trace_conjTranspose, Complex.star_def, Complex.conj_re, Matrix.trace_neg,
    Complex.neg_re] at h
  linarith

private lemma re_trace_skew_mul_herm_eq_zero {S M : Matrix (Fin d) (Fin d) ℂ}
    (hS : Sᴴ = -S) (hM : Mᴴ = M) : (S * M).trace.re = 0 := by
  have hst : star (S * M).trace = -(S * M).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hM, hS, Matrix.mul_neg,
      Matrix.trace_neg, Matrix.trace_mul_comm]
  have hre := congrArg Complex.re hst
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
  linarith

private lemma re_trace_skew_mul_conjTranspose {S M : Matrix (Fin d) (Fin d) ℂ} (hS : Sᴴ = -S) :
    (S * Mᴴ).trace.re = -(S * M).trace.re := by
  have hst : star (S * Mᴴ).trace = -(S * M).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hS, Matrix.mul_neg, Matrix.trace_neg, Matrix.trace_mul_comm M S]
  simpa only [Complex.star_def, Complex.conj_re, Complex.neg_re] using congrArg Complex.re hst

private lemma re_trace_skew_mul_sub_conjTranspose' {S M : Matrix (Fin d) (Fin d) ℂ} (hS : Sᴴ = -S) :
    (S * (M - Mᴴ)).trace.re = 2 * (S * M).trace.re := by
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, re_trace_skew_mul_conjTranspose hS]
  ring

private lemma isSkewHermitian_I_smul {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) :
    (Complex.I • H)ᴴ = -(Complex.I • H) := by
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, hH.eq, neg_smul]

/-- Exact time derivative of `‖U_i(t) - U_j(t)‖_F^2` along a continuous Lohe matrix solution
`(B-1)` (`main.tex:214–233`). -/
theorem hasDerivAt_frobNorm_sub_sq_loheSol {H : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ k, (H k).IsHermitian) {κ : ℝ} {U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hU : IsContinuousLoheMatrixSol H κ U)
    (hU₀ : ∀ k, U k 0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    {t : ℝ} (ht : 0 < t) (i j : Fin N) :
    HasDerivAt (fun s ↦ frobNorm (U i s - U j s) ^ 2)
      (2 * ((Complex.I • (H i - H j)) * ((U i t - U j t) * (U j t)ᴴ)).trace.re -
        κ * homogTermA (fun k ↦ U k t) i j 1) t := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨_, hU_deriv⟩ := isContinuousLoheMatrixSol_iff.1 hU
  have hUi_u : U i t * (U i t)ᴴ = 1 := (hU.mem_unitaryGroup hH hU₀ i ht.le).2
  have hUj_u : U j t * (U j t)ᴴ = 1 := (hU.mem_unitaryGroup hH hU₀ j ht.le).2
  let D : ℝ → Matrix (Fin d) (Fin d) ℂ := fun s ↦ U i s - U j s
  let Ut : Fin N → Matrix (Fin d) (Fin d) ℂ := fun k ↦ U k t
  let A_i := -(Complex.I) • H i + (κ : ℂ) • skewCoupling Ut i
  let A_j := -(Complex.I) • H j + (κ : ℂ) • skewCoupling Ut j
  have hD_d : HasDerivAt D (A_i * U i t - A_j * U j t) t :=
    (hU_deriv i t ht).sub (hU_deriv j t ht)
  have hsq_d := hasDerivAt_re_trace (hasDerivAt_frobMul hD_d (hasDerivAt_conjTranspose hD_d))
  have hfun_eq : (fun s ↦ (D s * (D s)ᴴ).trace.re) = fun s ↦ frobNorm (U i s - U j s) ^ 2 :=
    funext fun s ↦ (frobNorm_sq_eq_re_trace_mul_conjTranspose (U i s - U j s)).symm
  rw [hfun_eq] at hsq_d
  refine hsq_d.congr_deriv ?_
  have hconj : D t * (A_i * U i t - A_j * U j t)ᴴ = ((A_i * U i t - A_j * U j t) * (D t)ᴴ)ᴴ := by
    simp [Matrix.conjTranspose_mul]
  rw [hconj, re_trace_add_conjTranspose]
  have hΔ_i_skew : (skewCoupling Ut i)ᴴ = -skewCoupling Ut i := conjTranspose_skewCoupling Ut i
  have hΔ_j_skew : (skewCoupling Ut j)ᴴ = -skewCoupling Ut j := conjTranspose_skewCoupling Ut j
  have hΔ_ij_skew : (skewCoupling Ut i - skewCoupling Ut j)ᴴ =
      -(skewCoupling Ut i - skewCoupling Ut j) := by
    rw [Matrix.conjTranspose_sub, hΔ_i_skew, hΔ_j_skew]; abel
  have hHI_i_skew : (Complex.I • H i)ᴴ = -(Complex.I • H i) := isSkewHermitian_I_smul (hH i)
  have hHI_j_skew : (Complex.I • H j)ᴴ = -(Complex.I • H j) := isSkewHermitian_I_smul (hH j)
  have hHI_ij_skew : (Complex.I • (H i - H j))ᴴ = -(Complex.I • (H i - H j)) :=
    isSkewHermitian_I_smul ((hH i).sub (hH j))
  have hsmul_κ : ∀ M : Matrix (Fin d) (Fin d) ℂ, ((κ : ℂ) • M).trace.re = κ * M.trace.re := by
    intro M; rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have hP_re : ((A_i * U i t - A_j * U j t) * (D t)ᴴ).trace.re =
      ((Complex.I • (H i - H j)) * ((U i t - U j t) * (U j t)ᴴ)).trace.re -
        κ * ((skewCoupling Ut i - skewCoupling Ut j) * (U i t * (U j t)ᴴ)).trace.re := by
    have hsplit : (A_i * U i t - A_j * U j t) * (D t)ᴴ =
        -(Complex.I • H i) + (Complex.I • H i) * (U i t * (U j t)ᴴ) +
          (Complex.I • H j) * (U j t * (U i t)ᴴ) - (Complex.I • H j) +
        (κ : ℂ) • ((skewCoupling Ut i - skewCoupling Ut i * (U i t * (U j t)ᴴ)) -
          (skewCoupling Ut j * (U j t * (U i t)ᴴ) - skewCoupling Ut j)) := by
      dsimp only [A_i, A_j, D]
      rw [Matrix.conjTranspose_sub]
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.neg_mul,
        Matrix.smul_mul, neg_smul, smul_sub, Matrix.mul_assoc, hUi_u, hUj_u, Matrix.mul_one]
      abel
    rw [hsplit, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_neg, Complex.add_re, Complex.sub_re, Complex.add_re, Complex.add_re,
      Complex.neg_re, hsmul_κ]
    have h0_Hi : (Complex.I • H i).trace.re = 0 := re_trace_skew_eq_zero hHI_i_skew
    have h0_Hj : (Complex.I • H j).trace.re = 0 := re_trace_skew_eq_zero hHI_j_skew
    have h0_Δi : (skewCoupling Ut i).trace.re = 0 := re_trace_skew_eq_zero hΔ_i_skew
    have h0_Δj : (skewCoupling Ut j).trace.re = 0 := re_trace_skew_eq_zero hΔ_j_skew
    have hH_cross : ((Complex.I • H j) * (U j t * (U i t)ᴴ)).trace.re =
        -((Complex.I • H j) * (U i t * (U j t)ᴴ)).trace.re := by
      have hc : U j t * (U i t)ᴴ = (U i t * (U j t)ᴴ)ᴴ := by simp [Matrix.conjTranspose_mul]
      rw [hc, re_trace_skew_mul_conjTranspose hHI_j_skew]
    have hΔ_cross : (skewCoupling Ut j * (U j t * (U i t)ᴴ)).trace.re =
        -(skewCoupling Ut j * (U i t * (U j t)ᴴ)).trace.re := by
      have hc : U j t * (U i t)ᴴ = (U i t * (U j t)ᴴ)ᴴ := by simp [Matrix.conjTranspose_mul]
      rw [hc, re_trace_skew_mul_conjTranspose hΔ_j_skew]
    have hH_unit : ((Complex.I • (H i - H j)) * ((U i t - U j t) * (U j t)ᴴ)).trace.re =
        ((Complex.I • (H i - H j)) * (U i t * (U j t)ᴴ)).trace.re := by
      rw [Matrix.sub_mul, hUj_u, Matrix.mul_sub, Matrix.mul_one, Matrix.trace_sub,
        Complex.sub_re, re_trace_skew_eq_zero hHI_ij_skew, sub_zero]
    rw [hH_unit, h0_Hi, h0_Hj, neg_zero, zero_add, sub_zero, hH_cross]
    simp only [Matrix.trace_sub, Complex.sub_re, h0_Δi, h0_Δj, zero_sub, sub_zero, hΔ_cross,
      smul_sub, Matrix.sub_mul]
    ring
  have hUU : U i t * (U j t)ᴴ - U j t * (U i t)ᴴ =
      U i t * (U j t)ᴴ - (U i t * (U j t)ᴴ)ᴴ := by
    simp [Matrix.conjTranspose_mul]
  have hΔ_ij_skew' : (skewCoupling (fun k ↦ U k t) i - skewCoupling (fun k ↦ U k t) j)ᴴ =
      -(skewCoupling (fun k ↦ U k t) i - skewCoupling (fun k ↦ U k t) j) := hΔ_ij_skew
  rw [hP_re, homogTermA_def, couplingTermA_one_eq, hUU,
    re_trace_skew_mul_sub_conjTranspose' hΔ_ij_skew']
  dsimp only [Ut]
  ring

/-- Upper bound on the time derivative of `‖U_i(t) - U_j(t)‖_F^2` along `(B-1)` via Lemma 5.6
(`\label{L5.5}`, `homogTermA_one_ge_ensembleDiam`). -/
theorem deriv_frobNorm_sub_sq_loheSol_le {H : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ k, (H k).IsHermitian) {κ : ℝ} (hκ : 0 ≤ κ)
    {U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hU : IsContinuousLoheMatrixSol H κ U)
    (hU₀ : ∀ k, U k 0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    {t : ℝ} (ht : 0 < t) (i j : Fin N) :
    ∃ d : ℝ, HasDerivAt (fun s ↦ frobNorm (U i s - U j s) ^ 2) d t ∧
      d ≤ -κ * (2 - ensembleDiam (fun k ↦ U k t) ^ 2) * frobNorm (U i t - U j t) ^ 2 +
        2 * ensembleDiam H * frobNorm (U i t - U j t) := by
  refine ⟨_, hasDerivAt_frobNorm_sub_sq_loheSol hH hU hU₀ ht i j, ?_⟩
  have hUj_conj : (U j t)ᴴ ∈ Matrix.unitaryGroup (Fin d) ℂ := Matrix.mem_unitaryGroup_iff.2
    (by rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]; exact
      (hU.mem_unitaryGroup hH hU₀ j ht.le).1)
  have htr_le : ((Complex.I • (H i - H j)) * ((U i t - U j t) * (U j t)ᴴ)).trace.re ≤
      ensembleDiam H * frobNorm (U i t - U j t) := by
    calc ((Complex.I • (H i - H j)) * ((U i t - U j t) * (U j t)ᴴ)).trace.re
        ≤ ‖((Complex.I • (H i - H j)) * ((U i t - U j t) * (U j t)ᴴ)).trace‖ :=
          (Complex.abs_re_le_norm _).trans' (le_abs_self _)
      _ ≤ frobNorm (Complex.I • (H i - H j)) * frobNorm ((U i t - U j t) * (U j t)ᴴ) :=
          norm_trace_mul_le_frobNorm _ _
      _ = frobNorm (H i - H j) * frobNorm (U i t - U j t) := by
          rw [frobNorm_smul, Complex.norm_I, one_mul, frobNorm_mul_unitary hUj_conj]
      _ ≤ ensembleDiam H * frobNorm (U i t - U j t) :=
          mul_le_mul_of_nonneg_right (frobNorm_sub_le_ensembleDiam H i j) (frobNorm_nonneg _)
  have hhom_le := mul_le_mul_of_nonneg_left
    (homogTermA_one_ge_ensembleDiam (fun k ↦ hU.mem_unitaryGroup hH hU₀ k ht.le) i j) hκ
  linarith

/-- Exact time derivative of `‖U_i(t) U_j(t)ᴴ - W_i(t) W_j(t)ᴴ‖_F^2` between two continuous
Lohe matrix solutions with identical Hamiltonians `H`: Hamiltonian terms cancel identically. -/
theorem hasDerivAt_frobNorm_relPos_sq_loheSol {H : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hH : ∀ k, (H k).IsHermitian) {κ : ℝ}
    {U W : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hU : IsContinuousLoheMatrixSol H κ U)
    (hU₀ : ∀ k, U k 0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hW : IsContinuousLoheMatrixSol H κ W)
    (hW₀ : ∀ k, W k 0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    {t : ℝ} (ht : 0 < t) (i j : Fin N) :
    HasDerivAt (fun s ↦ frobNorm (U i s * (U j s)ᴴ - W i s * (W j s)ᴴ) ^ 2)
      (-κ * relTermT (fun k ↦ U k t) (fun k ↦ W k t) i j 1) t := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨_, hU_deriv⟩ := isContinuousLoheMatrixSol_iff.1 hU
  obtain ⟨_, hW_deriv⟩ := isContinuousLoheMatrixSol_iff.1 hW
  let Ut : Fin N → Matrix (Fin d) (Fin d) ℂ := fun k ↦ U k t
  let Wt : Fin N → Matrix (Fin d) (Fin d) ℂ := fun k ↦ W k t
  let P : ℝ → Matrix (Fin d) (Fin d) ℂ := fun s ↦ U i s * (U j s)ᴴ
  let Q : ℝ → Matrix (Fin d) (Fin d) ℂ := fun s ↦ W i s * (W j s)ᴴ
  have hP_unit : P t * (P t)ᴴ = 1 := by
    have h1 := (hU.mem_unitaryGroup hH hU₀ i ht.le).2
    have h2 := (hU.mem_unitaryGroup hH hU₀ j ht.le).1
    rw [Matrix.star_eq_conjTranspose] at h1 h2
    dsimp only [P]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (U j t)ᴴ (U j t), h2, Matrix.one_mul, h1]
  have hQ_unit : Q t * (Q t)ᴴ = 1 := by
    have h1 := (hW.mem_unitaryGroup hH hW₀ i ht.le).2
    have h2 := (hW.mem_unitaryGroup hH hW₀ j ht.le).1
    rw [Matrix.star_eq_conjTranspose] at h1 h2
    dsimp only [Q]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (W j t)ᴴ (W j t), h2, Matrix.one_mul, h1]
  have hAU : ∀ k, (-(Complex.I) • H k + (κ : ℂ) • skewCoupling Ut k)ᴴ =
      -(-(Complex.I) • H k + (κ : ℂ) • skewCoupling Ut k) := fun k ↦ by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      (hH k).eq, conjTranspose_skewCoupling, show star (-Complex.I) = Complex.I by simp,
      show star (κ : ℂ) = (κ : ℂ) by simp, smul_neg, neg_add, neg_smul, neg_neg]
  have hAW : ∀ k, (-(Complex.I) • H k + (κ : ℂ) • skewCoupling Wt k)ᴴ =
      -(-(Complex.I) • H k + (κ : ℂ) • skewCoupling Wt k) := fun k ↦ by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
      (hH k).eq, conjTranspose_skewCoupling, show star (-Complex.I) = Complex.I by simp,
      show star (κ : ℂ) = (κ : ℂ) by simp, smul_neg, neg_add, neg_smul, neg_neg]
  have hP_d : HasDerivAt P
      ((-(Complex.I) • H i + (κ : ℂ) • skewCoupling Ut i) * P t -
        P t * (-(Complex.I) • H j + (κ : ℂ) • skewCoupling Ut j)) t := by
    refine (hasDerivAt_frobMul (hU_deriv i t ht)
      (hasDerivAt_conjTranspose (hU_deriv j t ht))).congr_deriv ?_
    rw [Matrix.conjTranspose_mul, hAU j]
    simp only [P, Matrix.mul_neg, Matrix.mul_assoc]; abel
  have hQ_d : HasDerivAt Q
      ((-(Complex.I) • H i + (κ : ℂ) • skewCoupling Wt i) * Q t -
        Q t * (-(Complex.I) • H j + (κ : ℂ) • skewCoupling Wt j)) t := by
    refine (hasDerivAt_frobMul (hW_deriv i t ht)
      (hasDerivAt_conjTranspose (hW_deriv j t ht))).congr_deriv ?_
    rw [Matrix.conjTranspose_mul, hAW j]
    simp only [Q, Matrix.mul_neg, Matrix.mul_assoc]; abel
  have hsq_d := hasDerivAt_re_trace (hasDerivAt_frobMul (hP_d.sub hQ_d)
    (hasDerivAt_conjTranspose (hP_d.sub hQ_d)))
  change HasDerivAt (fun s ↦ ((P s - Q s) * (P s - Q s)ᴴ).trace.re) _ t at hsq_d
  have hfun_eq : (fun s ↦ ((P s - Q s) * (P s - Q s)ᴴ).trace.re) =
      fun s ↦ frobNorm (U i s * (U j s)ᴴ - W i s * (W j s)ᴴ) ^ 2 :=
    funext fun s ↦ (frobNorm_sq_eq_re_trace_mul_conjTranspose _).symm
  rw [hfun_eq] at hsq_d
  refine hsq_d.congr_deriv ?_
  let X := P t - Q t
  let D' := (-(Complex.I) • H i + (κ : ℂ) • skewCoupling Ut i) * P t -
    P t * (-(Complex.I) • H j + (κ : ℂ) • skewCoupling Ut j) -
    ((-(Complex.I) • H i + (κ : ℂ) • skewCoupling Wt i) * Q t -
      Q t * (-(Complex.I) • H j + (κ : ℂ) • skewCoupling Wt j))
  have hconj : X * D'ᴴ = (D' * Xᴴ)ᴴ := by simp [Matrix.conjTranspose_mul]
  change (D' * Xᴴ + X * D'ᴴ).trace.re = _
  rw [hconj, re_trace_add_conjTranspose]
  have hD'_split : D' = (-(Complex.I) • H i) * X + X * (Complex.I • H j) +
      (κ : ℂ) • ((skewCoupling Ut i * P t - P t * skewCoupling Ut j) -
        (skewCoupling Wt i * Q t - Q t * skewCoupling Wt j)) := by
    dsimp only [D', X]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.smul_mul, Matrix.mul_smul, neg_smul, smul_sub]
    abel
  have hH1_zero : ((-(Complex.I) • H i) * (X * Xᴴ)).trace.re = 0 :=
    re_trace_skew_mul_herm_eq_zero
      (by rw [neg_smul, Matrix.conjTranspose_neg, isSkewHermitian_I_smul (hH i)])
      (by simp [Matrix.conjTranspose_mul])
  have hH2_zero : ((X * (Complex.I • H j)) * Xᴴ).trace.re = 0 := by
    have hcyc : ((X * (Complex.I • H j)) * Xᴴ).trace = ((Complex.I • H j) * (Xᴴ * X)).trace := by
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm X, Matrix.mul_assoc]
    rw [hcyc]
    exact re_trace_skew_mul_herm_eq_zero (isSkewHermitian_I_smul (hH j))
      (by simp [Matrix.conjTranspose_mul])
  have hsmul_κ : ∀ M : Matrix (Fin d) (Fin d) ℂ, ((κ : ℂ) • M).trace.re = κ * M.trace.re := by
    intro M; rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have hΔUi_skew : (skewCoupling Ut i)ᴴ = -skewCoupling Ut i := conjTranspose_skewCoupling Ut i
  have hΔUj_skew : (skewCoupling Ut j)ᴴ = -skewCoupling Ut j := conjTranspose_skewCoupling Ut j
  have hΔWi_skew : (skewCoupling Wt i)ᴴ = -skewCoupling Wt i := conjTranspose_skewCoupling Wt i
  have hΔWj_skew : (skewCoupling Wt j)ᴴ = -skewCoupling Wt j := conjTranspose_skewCoupling Wt j
  have hΔi_skew : (skewCoupling Ut i - skewCoupling Wt i)ᴴ =
      -(skewCoupling Ut i - skewCoupling Wt i) := by
    rw [Matrix.conjTranspose_sub, hΔUi_skew, hΔWi_skew]; abel
  have hΔj_skew : (skewCoupling Ut j - skewCoupling Wt j)ᴴ =
      -(skewCoupling Ut j - skewCoupling Wt j) := by
    rw [Matrix.conjTranspose_sub, hΔUj_skew, hΔWj_skew]; abel
  have hdiagP : ((skewCoupling Ut i * P t - P t * skewCoupling Ut j) * (P t)ᴴ).trace.re = 0 := by
    have heq : (skewCoupling Ut i * P t - P t * skewCoupling Ut j) * (P t)ᴴ =
        skewCoupling Ut i - P t * skewCoupling Ut j * (P t)ᴴ := by
      rw [Matrix.sub_mul, Matrix.mul_assoc, hP_unit, Matrix.mul_one]
    rw [heq, Matrix.trace_sub, Complex.sub_re, re_trace_skew_eq_zero hΔUi_skew,
      show (P t * skewCoupling Ut j * (P t)ᴴ).trace = ((P t)ᴴ * P t * skewCoupling Ut j).trace by
        rw [Matrix.trace_mul_comm (P t * skewCoupling Ut j), ← Matrix.mul_assoc,
          Matrix.mul_assoc ((P t)ᴴ)],
      show (P t)ᴴ * P t = 1 by
        have h1 := (hU.mem_unitaryGroup hH hU₀ i ht.le).1
        have h2 := (hU.mem_unitaryGroup hH hU₀ j ht.le).2
        rw [Matrix.star_eq_conjTranspose] at h1 h2
        dsimp only [P]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
          ← Matrix.mul_assoc (U i t)ᴴ (U i t), h1, Matrix.one_mul, h2],
      Matrix.one_mul, re_trace_skew_eq_zero hΔUj_skew, sub_zero]
  have hdiagQ : ((skewCoupling Wt i * Q t - Q t * skewCoupling Wt j) * (Q t)ᴴ).trace.re = 0 := by
    have heq : (skewCoupling Wt i * Q t - Q t * skewCoupling Wt j) * (Q t)ᴴ =
        skewCoupling Wt i - Q t * skewCoupling Wt j * (Q t)ᴴ := by
      rw [Matrix.sub_mul, Matrix.mul_assoc, hQ_unit, Matrix.mul_one]
    rw [heq, Matrix.trace_sub, Complex.sub_re, re_trace_skew_eq_zero hΔWi_skew,
      show (Q t * skewCoupling Wt j * (Q t)ᴴ).trace = ((Q t)ᴴ * Q t * skewCoupling Wt j).trace by
        rw [Matrix.trace_mul_comm (Q t * skewCoupling Wt j), ← Matrix.mul_assoc,
          Matrix.mul_assoc ((Q t)ᴴ)],
      show (Q t)ᴴ * Q t = 1 by
        have h1 := (hW.mem_unitaryGroup hH hW₀ i ht.le).1
        have h2 := (hW.mem_unitaryGroup hH hW₀ j ht.le).2
        rw [Matrix.star_eq_conjTranspose] at h1 h2
        dsimp only [Q]
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
          ← Matrix.mul_assoc (W i t)ᴴ (W i t), h1, Matrix.one_mul, h2],
      Matrix.one_mul, re_trace_skew_eq_zero hΔWj_skew, sub_zero]
  have hcross1 : (skewCoupling Wt i * Q t * (P t)ᴴ).trace.re =
      -(skewCoupling Wt i * (P t * (Q t)ᴴ)).trace.re := by
    have hc : Q t * (P t)ᴴ = (P t * (Q t)ᴴ)ᴴ := by simp [Matrix.conjTranspose_mul]
    rw [Matrix.mul_assoc, hc, re_trace_skew_mul_conjTranspose hΔWi_skew]
  have hcross2 : (P t * skewCoupling Ut j * (Q t)ᴴ).trace.re =
      -(skewCoupling Ut j * ((P t)ᴴ * Q t)).trace.re := by
    have hcyc : (P t * skewCoupling Ut j * (Q t)ᴴ).trace =
        (skewCoupling Ut j * ((Q t)ᴴ * P t)).trace := by
      rw [Matrix.trace_mul_comm (P t * skewCoupling Ut j), ← Matrix.mul_assoc,
        Matrix.trace_mul_comm ((Q t)ᴴ * P t)]
    have hc : (Q t)ᴴ * P t = ((P t)ᴴ * Q t)ᴴ := by simp [Matrix.conjTranspose_mul]
    rw [hcyc, hc, re_trace_skew_mul_conjTranspose hΔUj_skew]
  have hcross3 : (Q t * skewCoupling Wt j * (P t)ᴴ).trace.re =
      (skewCoupling Wt j * ((P t)ᴴ * Q t)).trace.re := by
    rw [Matrix.trace_mul_comm (Q t * skewCoupling Wt j), ← Matrix.mul_assoc,
      Matrix.trace_mul_comm ((P t)ᴴ * Q t)]
  have hDX_re : (D' * Xᴴ).trace.re =
      -(κ * (((skewCoupling Ut i - skewCoupling Wt i) * (P t * (Q t)ᴴ)).trace.re +
        ((skewCoupling Ut j - skewCoupling Wt j) * ((P t)ᴴ * Q t)).trace.re)) := by
    rw [hD'_split, Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc (-(Complex.I) • H i),
      Matrix.trace_add, Matrix.trace_add, Complex.add_re, Complex.add_re, hH1_zero, hH2_zero,
      zero_add, zero_add, Matrix.smul_mul, hsmul_κ]
    have hX_split : ((skewCoupling Ut i * P t - P t * skewCoupling Ut j -
        (skewCoupling Wt i * Q t - Q t * skewCoupling Wt j)) * Xᴴ).trace.re =
        ((skewCoupling Ut i * P t - P t * skewCoupling Ut j) * (P t)ᴴ).trace.re -
          ((skewCoupling Ut i * P t - P t * skewCoupling Ut j) * (Q t)ᴴ).trace.re -
          ((skewCoupling Wt i * Q t - Q t * skewCoupling Wt j) * (P t)ᴴ).trace.re +
          ((skewCoupling Wt i * Q t - Q t * skewCoupling Wt j) * (Q t)ᴴ).trace.re := by
      dsimp only [X]
      rw [Matrix.conjTranspose_sub, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re,
        Matrix.sub_mul _ _ (P t)ᴴ, Matrix.sub_mul _ _ (Q t)ᴴ,
        Matrix.trace_sub, Matrix.trace_sub, Complex.sub_re, Complex.sub_re]
      ring
    have hT2 : ((skewCoupling Ut i * P t - P t * skewCoupling Ut j) * (Q t)ᴴ).trace.re =
        (skewCoupling Ut i * (P t * (Q t)ᴴ)).trace.re +
          (skewCoupling Ut j * ((P t)ᴴ * Q t)).trace.re := by
      rw [Matrix.sub_mul _ _ (Q t)ᴴ, Matrix.trace_sub, Complex.sub_re,
        Matrix.mul_assoc (skewCoupling Ut i) (P t) (Q t)ᴴ, hcross2, sub_neg_eq_add]
    have hT3 : ((skewCoupling Wt i * Q t - Q t * skewCoupling Wt j) * (P t)ᴴ).trace.re =
        -(skewCoupling Wt i * (P t * (Q t)ᴴ)).trace.re -
          (skewCoupling Wt j * ((P t)ᴴ * Q t)).trace.re := by
      rw [Matrix.sub_mul _ _ (P t)ᴴ, Matrix.trace_sub, Complex.sub_re, hcross1, hcross3]
    rw [hX_split, hdiagP, hdiagQ, hT2, hT3]
    simp only [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
    ring
  have hrel1 : relTermT Ut Wt i j 1 =
      2 * ((skewCoupling Ut i - skewCoupling Wt i) * (P t * (Q t)ᴴ)).trace.re +
        2 * ((skewCoupling Ut j - skewCoupling Wt j) * ((P t)ᴴ * Q t)).trace.re := by
    rw [relTermT_one_eq]
    have hPQ1 : U i t * (U j t)ᴴ * (W j t * (W i t)ᴴ) - W i t * (W j t)ᴴ * (U j t * (U i t)ᴴ) =
        P t * (Q t)ᴴ - (P t * (Q t)ᴴ)ᴴ := by
      simp [P, Q, Matrix.conjTranspose_mul]
    have hPQ2 : U j t * (U i t)ᴴ * (W i t * (W j t)ᴴ) - W j t * (W i t)ᴴ * (U i t * (U j t)ᴴ) =
        (P t)ᴴ * Q t - ((P t)ᴴ * Q t)ᴴ := by
      simp [P, Q, Matrix.conjTranspose_mul]
    rw [hPQ1, hPQ2, Complex.add_re, re_trace_skew_mul_sub_conjTranspose' hΔi_skew,
      re_trace_skew_mul_sub_conjTranspose' hΔj_skew]
  rw [hDX_re, hrel1]
  ring

/-- `sInf` first-exit barrier principle on `[T_0, T_1]`: if a finite family of continuous functions
`f_p` starts strictly below `g` at `T_0` and any first contact `f_p(t) = g(t)` on `(T_0, T_1]`
with prior domination `f_q \le g` forces a strictly negative derivative of `f_p - g`, then
`f_p(t) < g(t)` throughout `[T_0, T_1]`. -/
theorem first_exit_barrier_lt {ι : Type*} [Finite ι] {f : ι → ℝ → ℝ} {g : ℝ → ℝ}
    {T₀ T₁ : ℝ} (_hT : T₀ ≤ T₁)
    (hf_cont : ∀ p, ContinuousOn (f p) (Icc T₀ T₁))
    (hg_cont : ContinuousOn g (Icc T₀ T₁))
    (hinit : ∀ p, f p T₀ < g T₀)
    (hbarrier : ∀ p, ∀ t ∈ Ioc T₀ T₁,
      f p t = g t → (∀ q, ∀ s ∈ Icc T₀ t, f q s ≤ g s) →
      ∃ d : ℝ, HasDerivAt (fun s ↦ f p s - g s) d t ∧ d < 0) :
    ∀ t ∈ Icc T₀ T₁, ∀ p, f p t < g t := by
  let S : Set ℝ := ⋃ p : ι, {t ∈ Icc T₀ T₁ | g t ≤ f p t}
  by_contra hnot
  push Not at hnot
  obtain ⟨t₀, ht₀, p₀, hp₀⟩ := hnot
  have hS_ne : S.Nonempty := ⟨t₀, mem_iUnion.2 ⟨p₀, ht₀, hp₀⟩⟩
  have hS_closed : IsClosed S := by
    refine isClosed_iUnion_of_finite fun p ↦ ?_
    have heq : {t ∈ Icc T₀ T₁ | g t ≤ f p t} = Icc T₀ T₁ ∩ (fun t ↦ f p t - g t) ⁻¹' Ici 0 := by
      ext t; simp [sub_nonneg]
    rw [heq]
    exact ((hf_cont p).sub hg_cont).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hS_bdd : BddBelow S := ⟨T₀, fun t ht ↦ by
    obtain ⟨_, ht_mem, _⟩ := mem_iUnion.1 ht; exact ht_mem.1⟩
  let tStar : ℝ := sInf S
  have htStar_mem : tStar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  obtain ⟨p, htStar_Icc, hp_ge⟩ := mem_iUnion.1 htStar_mem
  have htStar_gt : T₀ < tStar := lt_of_le_of_ne htStar_Icc.1 fun heq ↦ by
    have h0 := heq ▸ hp_ge
    linarith [hinit p]
  have hstrict_before : ∀ q, ∀ s ∈ Ico T₀ tStar, f q s < g s := by
    intro q s hs
    by_contra hle
    push Not at hle
    have hs_mem : s ∈ S := mem_iUnion.2 ⟨q, ⟨hs.1, hs.2.le.trans htStar_Icc.2⟩, hle⟩
    exact (csInf_le hS_bdd hs_mem).not_gt hs.2
  have hle_upto : ∀ q, ∀ s ∈ Icc T₀ tStar, f q s ≤ g s := by
    intro q s hs
    rcases eq_or_lt_of_le hs.2 with rfl | hs_lt
    · have hcont_q : ContinuousWithinAt (fun τ ↦ f q τ - g τ) (Icc T₀ T₁) tStar :=
        ((hf_cont q).sub hg_cont).continuousWithinAt htStar_Icc
      have hsub_oo : Ioo T₀ tStar ⊆ Icc T₀ T₁ :=
        fun τ hτ ↦ ⟨hτ.1.le, hτ.2.le.trans htStar_Icc.2⟩
      have hlim : Tendsto (fun τ ↦ f q τ - g τ) (𝓝[Ioo T₀ tStar] tStar) (𝓝 (f q tStar - g tStar)) :=
        hcont_q.tendsto.mono_left (nhdsWithin_mono tStar hsub_oo)
      have hne : (𝓝[Ioo T₀ tStar] tStar).NeBot := by
        rw [nhdsWithin_Ioo_eq_nhdsLT htStar_gt]; exact nhdsLT_neBot tStar
      have hle0 : f q tStar - g tStar ≤ 0 := le_of_tendsto hlim
        (eventually_nhdsWithin_of_forall fun τ hτ ↦ sub_nonpos.2
          ((hstrict_before q τ ⟨hτ.1.le, hτ.2⟩).le))
      linarith
    · exact (hstrict_before q s ⟨hs.1, hs_lt⟩).le
  have hp_eq : f p tStar = g tStar := le_antisymm (hle_upto p tStar ⟨htStar_Icc.1, le_rfl⟩) hp_ge
  obtain ⟨d, hd_deriv, hd_neg⟩ := hbarrier p tStar ⟨htStar_gt, htStar_Icc.2⟩ hp_eq hle_upto
  have hslope := hd_deriv.tendsto_slope_zero
  have h1 : ∀ᶠ δ : ℝ in 𝓝[≠] 0, δ⁻¹ * (f p (tStar + δ) - g (tStar + δ)) < 0 := by
    have hev := hslope.eventually (Iio_mem_nhds hd_neg)
    refine hev.mono fun δ hδ ↦ ?_
    simpa [hp_eq] using hδ
  have h2 : ∀ᶠ δ : ℝ in 𝓝[Iio (0 : ℝ)] 0,
      δ ∈ Ioo (T₀ - tStar) 0 ∧ δ⁻¹ * (f p (tStar + δ) - g (tStar + δ)) < 0 := by
    have hlt_mem : ∀ᶠ δ : ℝ in 𝓝[Iio (0 : ℝ)] 0, δ ∈ Ioo (T₀ - tStar) 0 :=
      Ioo_mem_nhdsLT (sub_neg.2 htStar_gt)
    exact hlt_mem.and (h1.filter_mono (nhdsWithin_mono 0 fun _ hδ ↦ ne_of_lt hδ))
  have : (𝓝[Iio (0 : ℝ)] 0).NeBot := nhdsLT_neBot 0
  obtain ⟨δ, hδ_Ioo, hδ_neg⟩ := h2.exists
  have hpos : 0 < f p (tStar + δ) - g (tStar + δ) := by
    have hinv_neg : δ⁻¹ < 0 := inv_neg''.2 hδ_Ioo.2
    exact pos_of_mul_neg_right hδ_neg hinv_neg.le
  have hmem_before : tStar + δ ∈ Ico T₀ tStar := ⟨by linarith [hδ_Ioo.1], by linarith [hδ_Ioo.2]⟩
  linarith [hstrict_before p (tStar + δ) hmem_before]

/-- Quadratic `sInf` first-exit barrier corollary for `g(t) = \varphi(t)^2` with `\varphi > 0`. -/
theorem first_exit_barrier_lt_sq {ι : Type*} [Finite ι] {f : ι → ℝ → ℝ} {φ : ℝ → ℝ}
    {T₀ T₁ : ℝ} (hT : T₀ ≤ T₁)
    (hf_cont : ∀ p, ContinuousOn (f p) (Icc T₀ T₁))
    (hφ_cont : ContinuousOn φ (Icc T₀ T₁))
    (_hφ_pos : ∀ t ∈ Icc T₀ T₁, 0 < φ t)
    (hinit : ∀ p, f p T₀ < φ T₀ ^ 2)
    (hbarrier : ∀ p, ∀ t ∈ Ioc T₀ T₁,
      f p t = φ t ^ 2 → (∀ q, ∀ s ∈ Icc T₀ t, f q s ≤ φ s ^ 2) →
      ∃ d φ' : ℝ, HasDerivAt (f p) d t ∧ HasDerivAt φ φ' t ∧ d < 2 * φ t * φ') :
    ∀ t ∈ Icc T₀ T₁, ∀ p, f p t < φ t ^ 2 := by
  refine first_exit_barrier_lt hT hf_cont (hφ_cont.fun_pow 2) hinit ?_
  intro p t ht hcontact hle
  obtain ⟨d, φ', hd, hφd, hlt⟩ := hbarrier p t ht hcontact hle
  have hsq : HasDerivAt (fun s ↦ φ s ^ 2) (2 * φ t * φ') t :=
    (hφd.fun_pow 2).congr_deriv (by norm_num)
  exact ⟨d - 2 * φ t * φ', hd.sub hsq, sub_neg.2 hlt⟩

end LoheDerivativesAndBarrier

/-! ### Proposition 2.3 and Non-Vacuity Witness -/

section Proposition22

variable {N d : ℕ}

/-- Time translation of a continuous Lohe matrix solution solves the same ODE on `[0, \infty)`. -/
theorem IsContinuousLoheMatrixSol.shift {H : Fin N → Matrix (Fin d) (Fin d) ℂ} {κ : ℝ}
    {U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ} (hU : IsContinuousLoheMatrixSol H κ U)
    {T₀ : ℝ} (hT₀ : 0 ≤ T₀) :
    IsContinuousLoheMatrixSol H κ (fun i s ↦ U i (T₀ + s)) := by
  open scoped Matrix.Norms.Frobenius in
  obtain ⟨hU_cont, hU_deriv⟩ := isContinuousLoheMatrixSol_iff.1 hU
  refine isContinuousLoheMatrixSol_iff.2 ⟨fun i ↦ ?_, fun i s hs ↦ ?_⟩
  · exact (hU_cont i).comp (continuous_const.add continuous_id).continuousOn
      fun τ hτ ↦ mem_Ici.2 (add_nonneg hT₀ hτ)
  · have hadd : HasDerivAt (fun x ↦ T₀ + x) 1 s := (hasDerivAt_id s).const_add T₀
    refine hasDerivAt_pi.2 fun a ↦ hasDerivAt_pi.2 fun b ↦ ?_
    have hent := (hasDerivAt_pi.1 ((hasDerivAt_pi.1
      (hU_deriv i (T₀ + s) (add_pos_of_nonneg_of_pos hT₀ hs))) a)) b
    exact (hent.scomp s hadd).congr_deriv (by simp)

private lemma continuousOn_frobNorm_sub_sq {U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hU : open scoped Matrix.Norms.Frobenius in ∀ i, ContinuousOn (U i) (Ici 0))
    {T₀ T₁ : ℝ} (hT₀ : 0 ≤ T₀) (p : Fin N × Fin N) :
    ContinuousOn (fun s ↦ frobNorm (U p.1 s - U p.2 s) ^ 2) (Icc T₀ T₁) := by
  open scoped Matrix.Norms.Frobenius in
  have hc : ContinuousOn (fun s ↦ U p.1 s - U p.2 s) (Icc T₀ T₁) :=
    ((hU p.1).sub (hU p.2)).mono (fun s hs ↦ mem_Ici.2 (hT₀.trans hs.1))
  simpa only [frobNorm_eq_norm] using hc.norm.fun_pow 2

/-- Explicit exponential diameter decay for `D(H) = 0, \kappa > 0, U_0 \in \mathcal{B}(\sqrt{2})`:
`\mathcal{D}(U(t)) \le \mathcal{D}(U(0)) e^{-\gamma t}` for some `\gamma > 0`. -/
theorem ensembleDiam_continuousLohe_le_exp_of_zero
    {H : Fin N → Matrix (Fin d) (Fin d) ℂ} (hH : ∀ k, (H k).IsHermitian)
    (hDH : ensembleDiam H = 0) {κ : ℝ} (hκ : 0 < κ)
    {U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ} (hU : IsContinuousLoheMatrixSol H κ U)
    (hU₀ : ∀ k, U k 0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hinit : (fun k ↦ U k 0) ∈ ensembleBall (Real.sqrt 2)) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ t : ℝ, 0 ≤ t →
      ensembleDiam (fun k ↦ U k t) ≤ ensembleDiam (fun k ↦ U k 0) * Real.exp (-γ * t) := by
  cases N with
  | zero =>
    refine ⟨1, one_pos, fun t _ ↦ by simp [ensembleDiam_def]⟩
  | succ m =>
    have : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
    let D₀ : ℝ := ensembleDiam (fun k ↦ U k 0)
    have hD₀_nonneg : 0 ≤ D₀ := ensembleDiam_nonneg _
    have hD₀_lt : D₀ < Real.sqrt 2 := mem_ensembleBall_iff.1 hinit
    let M₀ : ℝ := (D₀ + Real.sqrt 2) / 2
    have hM₀_lt : M₀ < Real.sqrt 2 := by dsimp only [M₀]; linarith
    have hM₀_nonneg : 0 ≤ M₀ := by dsimp only [M₀]; positivity
    have h2_sub_M₀ : 0 < 2 - M₀ ^ 2 := by
      have hsq : M₀ ^ 2 < (Real.sqrt 2) ^ 2 :=
        sq_lt_sq' (by linarith [Real.sqrt_nonneg 2]) hM₀_lt
      rw [Real.sq_sqrt zero_le_two] at hsq; linarith
    let γ₀ : ℝ := κ * (2 - M₀ ^ 2) / 4
    have hγ₀_pos : 0 < γ₀ := by dsimp only [γ₀]; positivity
    have hM_bound : ∀ M ∈ Ioo D₀ M₀, ∀ t : ℝ, 0 ≤ t →
        ensembleDiam (fun k ↦ U k t) < M * Real.exp (-γ₀ * t) := by
      intro M ⟨hMD₀, hMM₀⟩ t ht
      have hM_pos : 0 < M := hD₀_nonneg.trans_lt hMD₀
      let γM : ℝ := κ * (2 - M ^ 2) / 4
      have hγM_ge : γ₀ ≤ γM := by
        have hM2 : M ^ 2 ≤ M₀ ^ 2 := sq_le_sq' (by linarith) hMM₀.le
        dsimp only [γ₀, γM]; nlinarith
      let φ : ℝ → ℝ := fun s ↦ M * Real.exp (-γM * s)
      have hφ_cont : ContinuousOn φ (Icc 0 t) := by
        dsimp only [φ]; fun_prop
      have hbar := first_exit_barrier_lt_sq (ι := Fin (m + 1) × Fin (m + 1)) (φ := φ) ht
        (fun p ↦ continuousOn_frobNorm_sub_sq (isContinuousLoheMatrixSol_iff.1 hU).1 le_rfl p)
        hφ_cont
        (fun s _ ↦ mul_pos hM_pos (Real.exp_pos _))
        (fun p ↦ by
          have hp : frobNorm (U p.1 0 - U p.2 0) ≤ D₀ :=
            frobNorm_sub_le_ensembleDiam (fun k ↦ U k 0) p.1 p.2
          have hlt : frobNorm (U p.1 0 - U p.2 0) < M := hp.trans_lt hMD₀
          simpa [φ] using sq_lt_sq' (by linarith [frobNorm_nonneg (U p.1 0 - U p.2 0)]) hlt)
        (fun p s hs hcontact hle ↦ by
          obtain ⟨dU, hdU_deriv, hdU_le⟩ :=
            deriv_frobNorm_sub_sq_loheSol_le hH hκ.le hU hU₀ hs.1 p.1 p.2
          rw [hDH, mul_zero, zero_mul, add_zero] at hdU_le
          have hD_le : ensembleDiam (fun k ↦ U k s) ≤ φ s := by
            rw [ensembleDiam_le_iff]
            intro a b
            have hab := hle (a, b) s ⟨hs.1.le, le_rfl⟩
            exact (sq_le_sq₀ (frobNorm_nonneg _) (mul_pos hM_pos (Real.exp_pos _)).le).1 hab
          have hφ_le_M : φ s ≤ M := by
            dsimp only [φ]
            have hexp : Real.exp (-γM * s) ≤ 1 :=
              Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) hs.1.le)
            nlinarith
          have hD2_le : ensembleDiam (fun k ↦ U k s) ^ 2 ≤ M ^ 2 :=
            sq_le_sq' (by linarith [ensembleDiam_nonneg (fun k ↦ U k s)]) (hD_le.trans hφ_le_M)
          have hφ_deriv : HasDerivAt φ (-γM * φ s) s := by
            have hexp := ((hasDerivAt_id s).const_mul (-γM)).exp
            have hmul := hexp.const_mul M
            refine hmul.congr_deriv ?_
            dsimp only [φ]; simp only [id_eq]; ring
          have hφ_pos_s : 0 < φ s := mul_pos hM_pos (Real.exp_pos _)
          have hκ_pos : 0 < κ * (2 - M ^ 2) := by
            have hM2 : M ^ 2 ≤ M₀ ^ 2 := sq_le_sq' (by linarith) hMM₀.le
            exact mul_pos hκ (by linarith)
          have hmain_d : dU ≤ -κ * (2 - M ^ 2) * φ s ^ 2 := by
            rw [← hcontact]
            have h1 : 2 - M ^ 2 ≤ 2 - ensembleDiam (fun k ↦ U k s) ^ 2 := by linarith
            have h2 : κ * (2 - M ^ 2) ≤ κ * (2 - ensembleDiam (fun k ↦ U k s) ^ 2) :=
              mul_le_mul_of_nonneg_left h1 hκ.le
            have h3 := mul_le_mul_of_nonneg_right h2
              (sq_nonneg (frobNorm (U p.1 s - U p.2 s)))
            linarith
          have hrhs : 2 * φ s * (-γM * φ s) = -(κ * (2 - M ^ 2) / 2) * φ s ^ 2 := by
            dsimp only [γM]; ring
          refine ⟨dU, -γM * φ s, hdU_deriv, hφ_deriv, ?_⟩
          rw [hrhs]
          linarith [show 0 < κ * (2 - M ^ 2) / 2 * φ s ^ 2 by positivity])
      have hdiam_lt_φ : ensembleDiam (fun k ↦ U k t) < φ t := by
        rw [ensembleDiam_lt_iff]
        intro a b
        have hlt := hbar t ⟨ht, le_rfl⟩ (a, b)
        exact (sq_lt_sq₀ (frobNorm_nonneg _) (mul_pos hM_pos (Real.exp_pos _)).le).1 hlt
      have hexp_le : Real.exp (-γM * t) ≤ Real.exp (-γ₀ * t) :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (by linarith) ht)
      exact hdiam_lt_φ.trans_le (mul_le_mul_of_nonneg_left hexp_le hM_pos.le)
    refine ⟨γ₀, hγ₀_pos, fun t ht ↦ ?_⟩
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := min ((M₀ - D₀) / 2) ε
    have hδ_pos : 0 < δ := lt_min (by dsimp only [M₀]; linarith) hε
    have hMD₀ : D₀ < D₀ + δ := by linarith
    have hMM₀ : D₀ + δ < M₀ := by
      have h1 : δ ≤ (M₀ - D₀) / 2 := min_le_left _ _
      dsimp only [M₀] at h1 ⊢; linarith
    have hbound := (hM_bound (D₀ + δ) ⟨hMD₀, hMM₀⟩ t ht).le
    have hexp_le1 : Real.exp (-γ₀ * t) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht)
    have hδ_le_ε : δ ≤ ε := min_le_right _ _
    nlinarith

/-- Forward invariance of `\mathcal{B}(\sqrt{2})` when `D(H) = 0, \kappa > 0`. -/
theorem ensembleDiam_continuousLohe_mem_ball_of_zero
    {H : Fin N → Matrix (Fin d) (Fin d) ℂ} (hH : ∀ k, (H k).IsHermitian)
    (hDH : ensembleDiam H = 0) {κ : ℝ} (hκ : 0 < κ)
    {U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ} (hU : IsContinuousLoheMatrixSol H κ U)
    (hU₀ : ∀ k, U k 0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hinit : (fun k ↦ U k 0) ∈ ensembleBall (Real.sqrt 2))
    {t : ℝ} (ht : 0 ≤ t) :
    (fun k ↦ U k t) ∈ ensembleBall (Real.sqrt 2) := by
  obtain ⟨γ, hγ, hbd⟩ := ensembleDiam_continuousLohe_le_exp_of_zero hH hDH hκ hU hU₀ hinit
  rw [mem_ensembleBall_iff]
  have hexp : Real.exp (-γ * t) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht)
  have h1 : ensembleDiam (fun k ↦ U k t) ≤ ensembleDiam (fun k ↦ U k 0) :=
    (hbd t ht).trans (mul_le_of_le_one_right (ensembleDiam_nonneg _) hexp)
  exact h1.trans_lt (mem_ensembleBall_iff.1 hinit)

/-- Monotonicity of `\mathcal{D}(U(t))` on `[0, \infty)` when `D(H) = 0, \kappa > 0`, and
`U_0 \in \mathcal{B}(\sqrt{2})`. -/
theorem antitoneOn_ensembleDiam_continuousLohe_of_zero
    {H : Fin N → Matrix (Fin d) (Fin d) ℂ} (hH : ∀ k, (H k).IsHermitian)
    (hDH : ensembleDiam H = 0) {κ : ℝ} (hκ : 0 < κ)
    {U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ} (hU : IsContinuousLoheMatrixSol H κ U)
    (hU₀ : ∀ k, U k 0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hinit : (fun k ↦ U k 0) ∈ ensembleBall (Real.sqrt 2)) :
    AntitoneOn (fun t ↦ ensembleDiam (fun k ↦ U k t)) (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  have hU1_mem := ensembleDiam_continuousLohe_mem_ball_of_zero hH hDH hκ hU hU₀ hinit ht₁
  have hshift := hU.shift (mem_Ici.1 ht₁)
  have hU1_unit : ∀ k, U k (t₁ + 0) ∈ Matrix.unitaryGroup (Fin d) ℂ := fun k ↦ by
    rw [add_zero]; exact hU.mem_unitaryGroup hH hU₀ k ht₁
  obtain ⟨γ, hγ, hbd⟩ := ensembleDiam_continuousLohe_le_exp_of_zero hH hDH hκ hshift hU1_unit
    (by simpa [add_zero] using hU1_mem)
  have ht21 : 0 ≤ t₂ - t₁ := sub_nonneg.2 hle
  have hbd_t := hbd (t₂ - t₁) ht21
  have hexp : Real.exp (-γ * (t₂ - t₁)) ≤ 1 :=
    Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) ht21)
  simpa [add_sub_cancel, add_zero] using
    hbd_t.trans (mul_le_of_le_one_right (ensembleDiam_nonneg _) hexp)

/-- Strict contraction `\mathcal{D}(U(t)) < \mathcal{D}(U(0))` for `t > 0` when
`0 < \mathcal{D}(U(0)) < \sqrt{2}` and `D(H) = 0, \kappa > 0`. -/
theorem ensembleDiam_continuousLohe_lt_of_zero
    {H : Fin N → Matrix (Fin d) (Fin d) ℂ} (hH : ∀ k, (H k).IsHermitian)
    (hDH : ensembleDiam H = 0) {κ : ℝ} (hκ : 0 < κ)
    {U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ} (hU : IsContinuousLoheMatrixSol H κ U)
    (hU₀ : ∀ k, U k 0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hinit : (fun k ↦ U k 0) ∈ ensembleBall (Real.sqrt 2))
    (hD₀ : 0 < ensembleDiam (fun k ↦ U k 0)) {t : ℝ} (ht : 0 < t) :
    ensembleDiam (fun k ↦ U k t) < ensembleDiam (fun k ↦ U k 0) := by
  obtain ⟨γ, hγ, hbd⟩ := ensembleDiam_continuousLohe_le_exp_of_zero hH hDH hκ hU hU₀ hinit
  have hexp : Real.exp (-γ * t) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
  exact (hbd t ht.le).trans_lt (mul_lt_of_lt_one_right hD₀ hexp)

/-- **Proposition 2.3(i)** (`\label{P2.2}`, `main.tex:218–222`): under `D(H) = 0`, `\kappa > 0`,
and `U_0 \in \mathcal{B}(\sqrt{2})`, the ensemble diameter `\mathcal{D}(U(t))` converges to `0`
exponentially fast as `t \to \infty`. -/
theorem prop22_homog_diam_tendsto_zero
    {H : Fin N → Matrix (Fin d) (Fin d) ℂ} (hH : ∀ k, (H k).IsHermitian)
    (hDH : ensembleDiam H = 0) {κ : ℝ} (hκ : 0 < κ)
    {U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ} (hU : IsContinuousLoheMatrixSol H κ U)
    (hU₀ : ∀ k, U k 0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hinit : (fun k ↦ U k 0) ∈ ensembleBall (Real.sqrt 2)) :
    ∃ C γ : ℝ, 0 ≤ C ∧ 0 < γ ∧
      (∀ t : ℝ, 0 ≤ t → ensembleDiam (fun k ↦ U k t) ≤ C * Real.exp (-γ * t)) ∧
      Tendsto (fun t ↦ ensembleDiam (fun k ↦ U k t)) atTop (𝓝 0) := by
  obtain ⟨γ, hγ, hbd⟩ := ensembleDiam_continuousLohe_le_exp_of_zero hH hDH hκ hU hU₀ hinit
  refine ⟨ensembleDiam (fun k ↦ U k 0), γ, ensembleDiam_nonneg _, hγ, hbd, ?_⟩
  have hlim : Tendsto (fun t : ℝ ↦ ensembleDiam (fun k ↦ U k 0) * Real.exp (-γ * t))
      atTop (𝓝 0) := by
    have hexp : Tendsto (fun t : ℝ ↦ Real.exp (-γ * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
    simpa using hexp.const_mul (ensembleDiam (fun k ↦ U k 0))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · exact Eventually.of_forall fun t ↦ ensembleDiam_nonneg _
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hbd t ht

private lemma seventeen_div_27_lt_two_mul_rpow :
    (17 / 27 : ℝ) < 2 * (2 / 3 : ℝ) ^ ((3 : ℝ) / 2) := by
  have hsq : (17 / 27 : ℝ) ^ 2 < (2 * (2 / 3 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 := by
    have hrhs : (2 * (2 / 3 : ℝ) ^ ((3 : ℝ) / 2)) ^ 2 = 32 / 27 := by
      rw [mul_pow, ← Real.rpow_natCast ((2 / 3 : ℝ) ^ ((3 : ℝ) / 2)) 2,
        ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hrhs]; norm_num
  exact (sq_lt_sq₀ (by norm_num) (by positivity)).1 hsq

/-- In the Proposition 2.3(ii) coupling regime `0 < D` and `\kappa > (54/17) D`,
the smaller root `\alpha_1(2, 2 D / \kappa)` satisfies `0 < \alpha_1 < 1 / 3` (while
`\sqrt{2/3} < \alpha_2` is via `sqrt_div_three_lt_cubicAlpha2`). -/
theorem cubicAlpha1_two_lt_one_third {D κ : ℝ} (hD : 0 < D)
    (hκ : (54 / 17 : ℝ) * D < κ) :
    0 < cubicAlpha1 2 (2 * D / κ) ∧ cubicAlpha1 2 (2 * D / κ) < 1 / 3 := by
  have hκ_pos : 0 < κ := lt_trans (by positivity) hκ
  have hc₀ : 0 < 2 * D / κ := by positivity
  have hc_lt : 2 * D / κ < 17 / 27 := by
    rw [div_lt_iff₀ hκ_pos]; linarith
  have hc_adm : 2 * D / κ < 2 * (2 / 3 : ℝ) ^ ((3 : ℝ) / 2) :=
    hc_lt.trans seventeen_div_27_lt_two_mul_rpow
  have h13 : (1 / 3 : ℝ) ≤ Real.sqrt (2 / 3) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hlt_eval : 2 * D / κ < 2 * (1 / 3 : ℝ) - (1 / 3 : ℝ) ^ 3 := by
    norm_num at *; exact hc_lt
  refine ⟨(cubicAlpha1_pos_iff two_pos hc₀.le hc_adm).2 hc₀,
    cubicAlpha1_lt_of_lt_eval two_pos hc₀.le (by norm_num) h13 hlt_eval⟩

private lemma cubicAlpha2_antitone_c {c₁ c₂ : ℝ} (hc₁₀ : 0 ≤ c₁) (hc₁₂ : c₁ < c₂)
    (hc₂ : c₂ < 2 * (2 / 3 : ℝ) ^ ((3 : ℝ) / 2)) :
    cubicAlpha2 2 c₂ < cubicAlpha2 2 c₁ := by
  have hc₁ : c₁ < 2 * (2 / 3 : ℝ) ^ ((3 : ℝ) / 2) := hc₁₂.trans hc₂
  let x₁ := cubicAlpha2 2 c₁
  let x₂ := cubicAlpha2 2 c₂
  have hx₁_gt : Real.sqrt (2 / 3) < x₁ := sqrt_div_three_lt_cubicAlpha2 two_pos hc₁₀ hc₁
  have hx₂_gt : Real.sqrt (2 / 3) < x₂ :=
    sqrt_div_three_lt_cubicAlpha2 two_pos (hc₁₀.trans hc₁₂.le) hc₂
  have hsq : Real.sqrt (2 / 3) ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have hx₁_sq : 2 / 3 < x₁ ^ 2 := by nlinarith [hsq, Real.sqrt_nonneg (2 / 3)]
  have hx₂_sq : 2 / 3 < x₂ ^ 2 := by nlinarith [hsq, Real.sqrt_nonneg (2 / 3)]
  have hprod : 2 / 3 < x₁ * x₂ := by nlinarith [hsq, Real.sqrt_nonneg (2 / 3)]
  have hdiff : (2 * x₂ - x₂ ^ 3) - (2 * x₁ - x₁ ^ 3) =
      (x₂ - x₁) * (2 - (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2)) := by ring
  rw [cubicAlpha2_eq two_pos (hc₁₀.trans hc₁₂.le) hc₂, cubicAlpha2_eq two_pos hc₁₀ hc₁] at hdiff
  have hpos : 0 < c₂ - c₁ := sub_pos.2 hc₁₂
  have hneg : 2 - (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2) < 0 := by linarith
  by_contra hle
  push Not at hle
  have hnonpos : (x₂ - x₁) * (2 - (x₁ ^ 2 + x₁ * x₂ + x₂ ^ 2)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hle) hneg.le
  linarith

private lemma ensembleBall_forward_invariant_continuousLohe
    {H : Fin N → Matrix (Fin d) (Fin d) ℂ} (hH : ∀ k, (H k).IsHermitian)
    (hDH : 0 < ensembleDiam H) {κ : ℝ} (hκ_pos : 0 < κ)
    {U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ} (hU : IsContinuousLoheMatrixSol H κ U)
    (hU₀ : ∀ k, U k 0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    {η T₀ : ℝ} (hT₀ : 0 ≤ T₀)
    (hc_adm : 2 * ensembleDiam H / κ < 2 * (2 / 3 : ℝ) ^ ((3 : ℝ) / 2))
    (hη_gt : cubicAlpha1 2 (2 * ensembleDiam H / κ) < η)
    (hη_lt : η < cubicAlpha2 2 (2 * ensembleDiam H / κ))
    (hT₀_mem : (fun k ↦ U k T₀) ∈ ensembleBall η) :
    ∀ t : ℝ, T₀ ≤ t → ensembleDiam (fun k ↦ U k t) < η := by
  have hN_ne : N ≠ 0 := by rintro rfl; simp [ensembleDiam_def] at hDH
  have : NeZero N := ⟨hN_ne⟩
  obtain ⟨c, hc_eq⟩ : ∃ c : ℝ, c = 2 * ensembleDiam H / κ := ⟨_, rfl⟩
  have hc₀ : 0 < c := by rw [hc_eq]; positivity
  have hc_adm' : c < 2 * (2 / 3 : ℝ) ^ ((3 : ℝ) / 2) := hc_eq ▸ hc_adm
  obtain ⟨α₁, hα₁_eq⟩ : ∃ x : ℝ, x = cubicAlpha1 2 c := ⟨_, rfl⟩
  obtain ⟨α₂, hα₂_eq⟩ : ∃ x : ℝ, x = cubicAlpha2 2 c := ⟨_, rfl⟩
  obtain ⟨α₃, hα₃_eq⟩ : ∃ x : ℝ, x = cubicAlpha3 2 c := ⟨_, rfl⟩
  have hα₁_pos : 0 < α₁ := by
    rw [hα₁_eq]; exact (cubicAlpha1_pos_iff two_pos hc₀.le hc_adm').2 hc₀
  have hα₁_lt : α₁ < η := by rw [hα₁_eq, hc_eq]; exact hη_gt
  have hη_lt_α₂ : η < α₂ := by rw [hα₂_eq, hc_eq]; exact hη_lt
  have hη_pos : 0 < η := hα₁_pos.trans hα₁_lt
  have hα₃_neg : α₃ < 0 := by rw [hα₃_eq]; exact cubicAlpha3_neg two_pos hc₀.le hc_adm'
  have hη_eval : 0 < 2 * η - η ^ 3 - c := by
    have hv := cubic_vieta_factorization two_pos hc₀.le hc_adm' η
    rw [← hα₁_eq, ← hα₂_eq, ← hα₃_eq] at hv
    have heq : 2 * η - η ^ 3 - c = (η - α₃) * (η - α₁) * (α₂ - η) := by
      linear_combination -hv
    rw [heq]
    exact mul_pos (mul_pos (by linarith) (sub_pos.2 hα₁_lt)) (sub_pos.2 hη_lt_α₂)
  intro t ht
  have hbar₂ := first_exit_barrier_lt_sq (ι := Fin N × Fin N) (φ := fun _ ↦ η) ht
    (fun p ↦ continuousOn_frobNorm_sub_sq (isContinuousLoheMatrixSol_iff.1 hU).1 hT₀ p)
    continuousOn_const
    (fun _ _ ↦ hη_pos)
    (fun p ↦ by
      have hp : frobNorm (U p.1 T₀ - U p.2 T₀) < η :=
        (frobNorm_sub_le_ensembleDiam (fun k ↦ U k T₀) p.1 p.2).trans_lt
          (mem_ensembleBall_iff.1 hT₀_mem)
      exact sq_lt_sq' (by linarith [frobNorm_nonneg (U p.1 T₀ - U p.2 T₀)]) hp)
    (fun p s hs hcontact hle ↦ by
      have hs_pos : 0 < s := lt_of_le_of_lt hT₀ hs.1
      obtain ⟨dU, hdU_deriv, hdU_le⟩ :=
        deriv_frobNorm_sub_sq_loheSol_le hH hκ_pos.le hU hU₀ hs_pos p.1 p.2
      have hD_le : ensembleDiam (fun k ↦ U k s) ≤ η := by
        rw [ensembleDiam_le_iff]
        intro a b
        have hab := hle (a, b) s ⟨hs.1.le, le_rfl⟩
        exact (sq_le_sq₀ (frobNorm_nonneg _) hη_pos.le).1 hab
      have hD_ge : η ≤ ensembleDiam (fun k ↦ U k s) := by
        have h1 : η = frobNorm (U p.1 s - U p.2 s) :=
          (sq_eq_sq₀ hη_pos.le (frobNorm_nonneg _)).1 hcontact.symm
        rw [h1]; exact frobNorm_sub_le_ensembleDiam (fun k ↦ U k s) p.1 p.2
      have hD_eq : ensembleDiam (fun k ↦ U k s) = η := le_antisymm hD_le hD_ge
      have hfrob_eq : frobNorm (U p.1 s - U p.2 s) = η :=
        (sq_eq_sq₀ (frobNorm_nonneg _) hη_pos.le).1 hcontact
      rw [hD_eq, hfrob_eq] at hdU_le
      have hc_id : 2 * ensembleDiam H = κ * c := by
        rw [hc_eq, mul_div_cancel₀ _ hκ_pos.ne']
      have hdU_neg : dU ≤ -κ * η * (2 * η - η ^ 3 - c) :=
        hdU_le.trans_eq (by rw [hc_id]; ring)
      refine ⟨dU, 0, hdU_deriv, hasDerivAt_const s η, ?_⟩
      rw [mul_zero]
      have hneg_rhs : -κ * η * (2 * η - η ^ 3 - c) < 0 := by
        rw [neg_mul, neg_mul]
        exact neg_lt_zero.2 (mul_pos (mul_pos hκ_pos hη_pos) hη_eval)
      exact hdU_neg.trans_lt hneg_rhs)
  rw [ensembleDiam_lt_iff]
  intro a b
  exact (sq_lt_sq₀ (frobNorm_nonneg _) hη_pos.le).1 (hbar₂ t ⟨ht, le_rfl⟩ (a, b))

/-- Finite-time entry into `\mathcal{B}(\eta)` for heterogeneous continuous Lohe matrix dynamics
(Proposition 2.3(ii), `main.tex:225–231`): for `\eta \in (\alpha_1, 1/3)`, the
solution enters and remains in `\mathcal{B}(\eta)` after some finite time `T_0 \ge 0`. -/
theorem finite_time_entry_continuousLohe
    {H : Fin N → Matrix (Fin d) (Fin d) ℂ} (hH : ∀ k, (H k).IsHermitian)
    (hDH : 0 < ensembleDiam H) {κ κ_e : ℝ}
    (hκ_e : (54 / 17 : ℝ) * ensembleDiam H < κ_e) (hκ : κ_e < κ)
    {U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ} (hU : IsContinuousLoheMatrixSol H κ U)
    (hU₀ : ∀ k, U k 0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hinit : (fun k ↦ U k 0) ∈ ensembleBall (cubicAlpha2 2 (2 * ensembleDiam H / κ_e)))
    {η : ℝ} (hη : η ∈ Ioo (cubicAlpha1 2 (2 * ensembleDiam H / κ)) (1 / 3)) :
    ∃ T₀ : ℝ, 0 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t → ensembleDiam (fun k ↦ U k t) < η := by
  have hN_ne : N ≠ 0 := by
    rintro rfl; simp [ensembleDiam_def] at hDH
  have : NeZero N := ⟨hN_ne⟩
  have hκ_e_pos : 0 < κ_e := lt_trans (by positivity) hκ_e
  have hκ_pos : 0 < κ := hκ_e_pos.trans hκ
  obtain ⟨c, hc_eq⟩ : ∃ c : ℝ, c = 2 * ensembleDiam H / κ := ⟨_, rfl⟩
  obtain ⟨c_e, hce_eq⟩ : ∃ c_e : ℝ, c_e = 2 * ensembleDiam H / κ_e := ⟨_, rfl⟩
  have hc₀ : 0 < c := by rw [hc_eq]; positivity
  have hc_lt_ce : c < c_e := by
    rw [hc_eq, hce_eq]; exact div_lt_div_of_pos_left (by positivity) hκ_e_pos hκ
  have hce_lt : c_e < 17 / 27 := by
    rw [hce_eq, div_lt_iff₀ hκ_e_pos]; linarith
  have hce_adm : c_e < 2 * (2 / 3 : ℝ) ^ ((3 : ℝ) / 2) :=
    hce_lt.trans seventeen_div_27_lt_two_mul_rpow
  have hc_adm : c < 2 * (2 / 3 : ℝ) ^ ((3 : ℝ) / 2) := hc_lt_ce.trans hce_adm
  obtain ⟨α₁, hα₁_eq⟩ : ∃ x : ℝ, x = cubicAlpha1 2 c := ⟨_, rfl⟩
  obtain ⟨α₂, hα₂_eq⟩ : ∃ x : ℝ, x = cubicAlpha2 2 c := ⟨_, rfl⟩
  obtain ⟨α₃, hα₃_eq⟩ : ∃ x : ℝ, x = cubicAlpha3 2 c := ⟨_, rfl⟩
  obtain ⟨α_e, hαe_eq⟩ : ∃ x : ℝ, x = cubicAlpha2 2 c_e := ⟨_, rfl⟩
  have hα₁_pos : 0 < α₁ := by
    rw [hα₁_eq]; exact (cubicAlpha1_pos_iff two_pos hc₀.le hc_adm).2 hc₀
  have hα₁_lt_η : α₁ < η := by rw [hα₁_eq, hc_eq]; exact hη.1
  have hη_pos : 0 < η := hα₁_pos.trans hα₁_lt_η
  have hα_e_lt_α₂ : α_e < α₂ := by
    rw [hαe_eq, hα₂_eq]; exact cubicAlpha2_antitone_c hc₀.le hc_lt_ce hce_adm
  have h13_lt_α_e : (1 / 3 : ℝ) < α_e := by
    have h13_lt_sqrt : (1 / 3 : ℝ) < Real.sqrt (2 / 3) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 3)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [hαe_eq]
    exact h13_lt_sqrt.trans
      (sqrt_div_three_lt_cubicAlpha2 two_pos (hc₀.le.trans hc_lt_ce.le) hce_adm)
  have hη_lt_α_e : η < α_e := hη.2.trans h13_lt_α_e
  obtain ⟨D₀, hD₀_eq⟩ : ∃ x : ℝ, x = ensembleDiam (fun k ↦ U k 0) := ⟨_, rfl⟩
  have hD₀_lt : D₀ < α_e := by
    rw [hD₀_eq, hαe_eq, hce_eq]; exact mem_ensembleBall_iff.1 hinit
  obtain ⟨M, hM_eq⟩ : ∃ M : ℝ, M = (max D₀ η + α_e) / 2 := ⟨_, rfl⟩
  have hD₀_lt_M : D₀ < M := by
    rw [hM_eq]; linarith [le_max_left D₀ η, max_lt hD₀_lt hη_lt_α_e]
  have hη_lt_M : η < M := by
    rw [hM_eq]; linarith [le_max_right D₀ η, max_lt hD₀_lt hη_lt_α_e]
  have hM_lt_α_e : M < α_e := by
    rw [hM_eq]; linarith [max_lt hD₀_lt hη_lt_α_e]
  have hM_lt_α₂ : M < α₂ := hM_lt_α_e.trans hα_e_lt_α₂
  have hα₃_neg : α₃ < 0 := by rw [hα₃_eq]; exact cubicAlpha3_neg two_pos hc₀.le hc_adm
  obtain ⟨δ, hδ_eq⟩ : ∃ δ : ℝ, δ = (η - α₃) * (η - α₁) * (α₂ - M) := ⟨_, rfl⟩
  have hδ_pos : 0 < δ := by
    rw [hδ_eq]
    have h1 : 0 < η - α₃ := by linarith
    have h2 : 0 < η - α₁ := sub_pos.2 hα₁_lt_η
    have h3 : 0 < α₂ - M := sub_pos.2 hM_lt_α₂
    exact mul_pos (mul_pos h1 h2) h3
  have hcubic_ge : ∀ x ∈ Icc η M, δ ≤ 2 * x - x ^ 3 - c := by
    intro x ⟨hx₁, hx₂⟩
    have hv := cubic_vieta_factorization two_pos hc₀.le hc_adm x
    rw [← hα₁_eq, ← hα₂_eq, ← hα₃_eq] at hv
    have heq : 2 * x - x ^ 3 - c = (x - α₃) * (x - α₁) * (α₂ - x) := by
      linear_combination -hv
    rw [heq, hδ_eq]
    have h1 : η - α₃ ≤ x - α₃ := by linarith
    have h2 : η - α₁ ≤ x - α₁ := by linarith
    have h3 : α₂ - M ≤ α₂ - x := by linarith
    have hη_sub : 0 ≤ η - α₁ := (sub_pos.2 hα₁_lt_η).le
    have hx_sub : 0 ≤ x - α₁ := hη_sub.trans h2
    have hx_sub3 : 0 ≤ x - α₃ := by linarith [h1, hη_pos, hα₃_neg]
    exact mul_le_mul (mul_le_mul h1 h2 hη_sub hx_sub3) h3
      (sub_pos.2 hM_lt_α₂).le (mul_nonneg hx_sub3 hx_sub)
  obtain ⟨r, hr_eq⟩ : ∃ r : ℝ, r = κ * δ / 4 := ⟨_, rfl⟩
  have hr_pos : 0 < r := by rw [hr_eq]; positivity
  obtain ⟨T₀, hT₀_eq⟩ : ∃ T₀ : ℝ, T₀ = (M - η) / r := ⟨_, rfl⟩
  have hT₀_pos : 0 < T₀ := by rw [hT₀_eq]; exact div_pos (sub_pos.2 hη_lt_M) hr_pos
  have hrT₀ : r * T₀ = M - η := by rw [hT₀_eq, mul_div_cancel₀ _ hr_pos.ne']
  let φ : ℝ → ℝ := fun s ↦ M - r * s
  have hφ_cont : ContinuousOn φ (Icc 0 T₀) := by dsimp only [φ]; fun_prop
  have hφ_T₀ : φ T₀ = η := by dsimp only [φ]; rw [hrT₀]; ring
  have hφ_mem : ∀ s ∈ Icc 0 T₀, φ s ∈ Icc η M := fun s ⟨hs₀, hs₁⟩ ↦ by
    dsimp only [φ]
    constructor
    · have : r * s ≤ r * T₀ := mul_le_mul_of_nonneg_left hs₁ hr_pos.le
      linarith
    · have : 0 ≤ r * s := mul_nonneg hr_pos.le hs₀
      linarith
  have hbar₁ := first_exit_barrier_lt_sq (ι := Fin N × Fin N) (φ := φ) hT₀_pos.le
    (fun p ↦ continuousOn_frobNorm_sub_sq (isContinuousLoheMatrixSol_iff.1 hU).1 le_rfl p)
    hφ_cont
    (fun s hs ↦ hη_pos.trans_le (hφ_mem s hs).1)
    (fun p ↦ by
      have hp : frobNorm (U p.1 0 - U p.2 0) ≤ D₀ := by
        rw [hD₀_eq]; exact frobNorm_sub_le_ensembleDiam (fun k ↦ U k 0) p.1 p.2
      have hlt : frobNorm (U p.1 0 - U p.2 0) < M := hp.trans_lt hD₀_lt_M
      simpa [φ] using sq_lt_sq' (by linarith [frobNorm_nonneg (U p.1 0 - U p.2 0)]) hlt)
    (fun p s hs hcontact hle ↦ by
      obtain ⟨dU, hdU_deriv, hdU_le⟩ :=
        deriv_frobNorm_sub_sq_loheSol_le hH hκ_pos.le hU hU₀ hs.1 p.1 p.2
      have hφ_mem_s := hφ_mem s ⟨hs.1.le, hs.2⟩
      have hφ_pos_s : 0 < φ s := hη_pos.trans_le hφ_mem_s.1
      have hD_le : ensembleDiam (fun k ↦ U k s) ≤ φ s := by
        rw [ensembleDiam_le_iff]
        intro a b
        have hab := hle (a, b) s ⟨hs.1.le, le_rfl⟩
        exact (sq_le_sq₀ (frobNorm_nonneg _) hφ_pos_s.le).1 hab
      have hD_ge : φ s ≤ ensembleDiam (fun k ↦ U k s) := by
        have h1 : φ s = frobNorm (U p.1 s - U p.2 s) :=
          (sq_eq_sq₀ hφ_pos_s.le (frobNorm_nonneg _)).1 hcontact.symm
        rw [h1]; exact frobNorm_sub_le_ensembleDiam (fun k ↦ U k s) p.1 p.2
      have hD_eq : ensembleDiam (fun k ↦ U k s) = φ s := le_antisymm hD_le hD_ge
      have hfrob_eq : frobNorm (U p.1 s - U p.2 s) = φ s :=
        (sq_eq_sq₀ (frobNorm_nonneg _) hφ_pos_s.le).1 hcontact
      rw [hD_eq, hfrob_eq] at hdU_le
      have hc_id : 2 * ensembleDiam H = κ * c := by
        rw [hc_eq, mul_div_cancel₀ _ hκ_pos.ne']
      have hdU_cubic : dU ≤ -κ * φ s * (2 * φ s - φ s ^ 3 - c) :=
        hdU_le.trans_eq (by rw [hc_id]; ring)
      have hδ_s : δ ≤ 2 * φ s - φ s ^ 3 - c := hcubic_ge (φ s) hφ_mem_s
      have hdU_lt : dU ≤ -κ * φ s * δ := by
        have hneg : -κ * φ s ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 hκ_pos.le) hφ_pos_s.le
        exact hdU_cubic.trans (mul_le_mul_of_nonpos_left hδ_s hneg)
      have hφ_deriv : HasDerivAt φ (-r) s := by
        simpa [φ] using ((hasDerivAt_id s).const_mul r).const_sub M
      refine ⟨dU, -r, hdU_deriv, hφ_deriv, ?_⟩
      have hr_id : 2 * φ s * (-r) = -(κ * φ s * δ) / 2 := by rw [hr_eq]; ring
      rw [hr_id]
      have hpos_prod : 0 < κ * φ s * δ := mul_pos (mul_pos hκ_pos hφ_pos_s) hδ_pos
      have hltA : dU ≤ -(κ * φ s * δ) := hdU_lt.trans_eq (by ring)
      linarith)
  have hT₀_mem : (fun k ↦ U k T₀) ∈ ensembleBall η := by
    rw [mem_ensembleBall_iff, ensembleDiam_lt_iff]
    intro a b
    have hlt := hbar₁ T₀ ⟨hT₀_pos.le, le_rfl⟩ (a, b)
    rw [hφ_T₀] at hlt
    exact (sq_lt_sq₀ (frobNorm_nonneg _) hη_pos.le).1 hlt
  have hη_lt_α₂ : η < cubicAlpha2 2 (2 * ensembleDiam H / κ) := by
    rw [← hc_eq, ← hα₂_eq]; exact hη_lt_α_e.trans hα_e_lt_α₂
  exact ⟨T₀, hT₀_pos.le, ensembleBall_forward_invariant_continuousLohe hH hDH hκ_pos hU hU₀
    hT₀_pos.le (hc_eq ▸ hc_adm) hη.1 hη_lt_α₂ hT₀_mem⟩

/-- Exponential orbital relative-position contraction between any two continuous Lohe matrix
solutions with identical Hamiltonians `H` residing in `\overline{\mathcal{B}(\eta)}` (`\eta < 1/2`)
on `[T_0, \infty)`. -/
theorem relPosDist_continuousLohe_contraction
    {H : Fin N → Matrix (Fin d) (Fin d) ℂ} (hH : ∀ k, (H k).IsHermitian)
    {κ : ℝ} (hκ : 0 < κ) {U W : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ}
    (hU : IsContinuousLoheMatrixSol H κ U)
    (hU₀ : ∀ k, U k 0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hW : IsContinuousLoheMatrixSol H κ W)
    (hW₀ : ∀ k, W k 0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    {T₀ η : ℝ} (hT₀ : 0 ≤ T₀) (hη : η < 1 / 2)
    (hU_ball : ∀ t : ℝ, T₀ ≤ t → (fun k ↦ U k t) ∈ closedEnsembleBall η)
    (hW_ball : ∀ t : ℝ, T₀ ≤ t → (fun k ↦ W k t) ∈ closedEnsembleBall η)
    {t : ℝ} (ht : T₀ ≤ t) :
    relPosDist (fun k ↦ U k t) (fun k ↦ W k t) ≤
      relPosDist (fun k ↦ U k T₀) (fun k ↦ W k T₀) *
        Real.exp (-(κ * (1 - 2 * η) / 2) * (t - T₀)) := by
  cases N with
  | zero => simp [relPosDist_def]
  | succ m =>
    have : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
    let γ : ℝ := κ * (1 - 2 * η) / 2
    have hγ_pos : 0 < γ := by dsimp only [γ]; linarith [mul_pos hκ (by linarith : 0 < 1 - 2 * η)]
    let R₀ : ℝ := relPosDist (fun k ↦ U k T₀) (fun k ↦ W k T₀)
    have hR₀_nonneg : 0 ≤ R₀ := relPosDist_nonneg _ _
    have hcont_rel : ∀ p : Fin (m + 1) × Fin (m + 1),
        ContinuousOn (fun s ↦ frobNorm (U p.1 s * (U p.2 s)ᴴ - W p.1 s * (W p.2 s)ᴴ) ^ 2)
          (Icc T₀ t) := fun p ↦ by
      open scoped Matrix.Norms.Frobenius in
      have hU_c := (isContinuousLoheMatrixSol_iff.1 hU).1
      have hW_c := (isContinuousLoheMatrixSol_iff.1 hW).1
      have hsub_Ici : Icc T₀ t ⊆ Ici 0 := fun s hs ↦ mem_Ici.2 (hT₀.trans hs.1)
      have hcU : ContinuousOn (fun s ↦ U p.1 s * (U p.2 s)ᴴ) (Icc T₀ t) :=
        ((hU_c p.1).mono hsub_Ici).mul
          ((continuous_conjTranspose_frob d).comp_continuousOn ((hU_c p.2).mono hsub_Ici))
      have hcW : ContinuousOn (fun s ↦ W p.1 s * (W p.2 s)ᴴ) (Icc T₀ t) :=
        ((hW_c p.1).mono hsub_Ici).mul
          ((continuous_conjTranspose_frob d).comp_continuousOn ((hW_c p.2).mono hsub_Ici))
      simpa only [frobNorm_eq_norm, Pi.sub_apply] using (hcU.sub hcW).norm.fun_pow 2
    have hbar_eps : ∀ ε : ℝ, 0 < ε →
        relPosDist (fun k ↦ U k t) (fun k ↦ W k t) <
          (R₀ + ε) * Real.exp (-γ * (t - T₀)) := fun ε hε ↦ by
      let M : ℝ := R₀ + ε
      have hM_pos : 0 < M := add_pos_of_nonneg_of_pos hR₀_nonneg hε
      let φ : ℝ → ℝ := fun s ↦ M * Real.exp (-γ * (s - T₀))
      have hφ_cont : ContinuousOn φ (Icc T₀ t) := by dsimp only [φ]; fun_prop
      have hbar := first_exit_barrier_lt_sq (ι := Fin (m + 1) × Fin (m + 1)) (φ := φ) ht
        hcont_rel hφ_cont
        (fun s _ ↦ mul_pos hM_pos (Real.exp_pos _))
        (fun p ↦ by
          have hp : frobNorm (U p.1 T₀ * (U p.2 T₀)ᴴ - W p.1 T₀ * (W p.2 T₀)ᴴ) ≤ R₀ :=
            frobNorm_relPos_le_relPosDist (fun k ↦ U k T₀) (fun k ↦ W k T₀) p.1 p.2
          have hlt : frobNorm (U p.1 T₀ * (U p.2 T₀)ᴴ - W p.1 T₀ * (W p.2 T₀)ᴴ) < M := by
            linarith
          have hnn := frobNorm_nonneg (U p.1 T₀ * (U p.2 T₀)ᴴ - W p.1 T₀ * (W p.2 T₀)ᴴ)
          simpa [φ] using sq_lt_sq' (by linarith) hlt)
        (fun p s hs hcontact hle ↦ by
          have hs_pos : 0 < s := lt_of_le_of_lt hT₀ hs.1
          have hderiv := hasDerivAt_frobNorm_relPos_sq_loheSol hH hU hU₀ hW hW₀ hs_pos p.1 p.2
          have hφ_pos_s : 0 < φ s := mul_pos hM_pos (Real.exp_pos _)
          have hR_le : relPosDist (fun k ↦ U k s) (fun k ↦ W k s) ≤ φ s := by
            rw [relPosDist_le_iff]
            intro a b
            have hab := hle (a, b) s ⟨hs.1.le, le_rfl⟩
            exact (sq_le_sq₀ (frobNorm_nonneg _) hφ_pos_s.le).1 hab
          have hR_ge : φ s ≤ relPosDist (fun k ↦ U k s) (fun k ↦ W k s) := by
            have h1 : φ s = frobNorm (U p.1 s * (U p.2 s)ᴴ - W p.1 s * (W p.2 s)ᴴ) :=
              (sq_eq_sq₀ hφ_pos_s.le (frobNorm_nonneg _)).1 hcontact.symm
            rw [h1]
            exact frobNorm_relPos_le_relPosDist (fun k ↦ U k s) (fun k ↦ W k s) p.1 p.2
          have hR_eq : relPosDist (fun k ↦ U k s) (fun k ↦ W k s) = φ s :=
            le_antisymm hR_le hR_ge
          have hT1_ge := relTermT_one_ge_two_two
            (fun k ↦ hU.mem_unitaryGroup hH hU₀ k hs_pos.le)
            (fun k ↦ hW.mem_unitaryGroup hH hW₀ k hs_pos.le) p.1 p.2
          have hDU : ensembleDiam (fun k ↦ U k s) ≤ η :=
            mem_closedEnsembleBall_iff.1 (hU_ball s hs.1.le)
          have hDW : ensembleDiam (fun k ↦ W k s) ≤ η :=
            mem_closedEnsembleBall_iff.1 (hW_ball s hs.1.le)
          have hT1_lower : 2 * (1 - 2 * η) * φ s ^ 2 ≤
              relTermT (fun k ↦ U k s) (fun k ↦ W k s) p.1 p.2 1 := by
            rw [hcontact, hR_eq] at hT1_ge
            have hdiam : (2 * ensembleDiam (fun k ↦ U k s) + 2 * ensembleDiam (fun k ↦ W k s)) *
                φ s ^ 2 ≤ 4 * η * φ s ^ 2 :=
              mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
            linarith
          have hd_le : -κ * relTermT (fun k ↦ U k s) (fun k ↦ W k s) p.1 p.2 1 ≤
              -2 * κ * (1 - 2 * η) * φ s ^ 2 := by
            have := mul_le_mul_of_nonneg_left hT1_lower hκ.le
            linarith
          have hφ_deriv : HasDerivAt φ (-γ * φ s) s := by
            have hexp := (((hasDerivAt_id s).sub_const T₀).const_mul (-γ)).exp
            have hmul := hexp.const_mul M
            refine hmul.congr_deriv ?_
            dsimp only [φ]; simp only [id_eq]; ring
          refine ⟨-κ * relTermT (fun k ↦ U k s) (fun k ↦ W k s) p.1 p.2 1, -γ * φ s,
            hderiv, hφ_deriv, ?_⟩
          have hrhs : 2 * φ s * (-γ * φ s) = -(κ * (1 - 2 * η)) * φ s ^ 2 := by
            dsimp only [γ]; ring
          rw [hrhs]
          have hpos_prod : 0 < κ * (1 - 2 * η) * φ s ^ 2 :=
            mul_pos (mul_pos hκ (by linarith)) (sq_pos_of_pos hφ_pos_s)
          linarith)
      rw [relPosDist_def]
      split_ifs with hne
      · rw [Finset.sup'_lt_iff]
        rintro ⟨a, b⟩ _
        exact (sq_lt_sq₀ (frobNorm_nonneg _) (mul_pos hM_pos (Real.exp_pos _)).le).1
          (hbar t ⟨ht, le_rfl⟩ (a, b))
      · exact False.elim (hne ⟨(0, 0), Finset.mem_univ _⟩)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hexp_le1 : Real.exp (-γ * (t - T₀)) ≤ 1 :=
      Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.2 ht))
    have hbd := (hbar_eps ε hε).le
    nlinarith

/-- **Proposition 2.3(ii)** (`\label{P2.2}`, `main.tex:225–231`): under `0 < D(H)`,
`\kappa > \kappa_e > (54 / 17) D(H)`, and `U_0 \in \mathcal{B}(\alpha)` where
`\alpha = \alpha_2(2, 2 D(H) / \kappa_e) \in (\sqrt{2/3}, \sqrt{2})`, the solution exhibits
exponential asymptotic state-locking. -/
theorem prop22_heterog_state_locking
    {H : Fin N → Matrix (Fin d) (Fin d) ℂ} (hH : ∀ k, (H k).IsHermitian)
    (hDH : 0 < ensembleDiam H) {κ κ_e : ℝ}
    (hκ_e : (54 / 17 : ℝ) * ensembleDiam H < κ_e) (hκ : κ_e < κ)
    {U : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ} (hU : IsContinuousLoheMatrixSol H κ U)
    (hU₀ : ∀ k, U k 0 ∈ Matrix.unitaryGroup (Fin d) ℂ)
    (hinit : (fun k ↦ U k 0) ∈ ensembleBall (cubicAlpha2 2 (2 * ensembleDiam H / κ_e))) :
    ExhibitsAsymptoticStateLocking U ∧
      ∃ L : Fin N → Fin N → Matrix (Fin d) (Fin d) ℂ, ∃ C γ : ℝ,
        0 < C ∧ 0 < γ ∧
        (open scoped Matrix.Norms.Frobenius in
          ∀ i j : Fin N, Tendsto (fun t ↦ U i t * (U j t)ᴴ) atTop (𝓝 (L i j))) ∧
        (∀ i j : Fin N, ∀ t : ℝ, 0 ≤ t →
          frobNorm (U i t * (U j t)ᴴ - L i j) ≤ C * Real.exp (-γ * t)) := by
  have hκ_e_pos : 0 < κ_e := lt_trans (by positivity) hκ_e
  have hκ_pos : 0 < κ := hκ_e_pos.trans hκ
  have hκ_54 : (54 / 17 : ℝ) * ensembleDiam H < κ := hκ_e.trans hκ
  obtain ⟨_, hα₁_lt⟩ := cubicAlpha1_two_lt_one_third hDH hκ_54
  let η : ℝ := (cubicAlpha1 2 (2 * ensembleDiam H / κ) + 1 / 3) / 2
  have hη_mem : η ∈ Ioo (cubicAlpha1 2 (2 * ensembleDiam H / κ)) (1 / 3) :=
    ⟨by dsimp only [η]; linarith, by dsimp only [η]; linarith⟩
  have hη_lt_half : η < 1 / 2 := hη_mem.2.trans (by norm_num)
  obtain ⟨T₀, hT₀_nonneg, hT₀_ball⟩ :=
    finite_time_entry_continuousLohe hH hDH hκ_e hκ hU hU₀ hinit hη_mem
  let γ : ℝ := κ * (1 - 2 * η) / 2
  have hγ_pos : 0 < γ := by dsimp only [γ]; linarith [mul_pos hκ_pos (by linarith : 0 < 1 - 2 * η)]
  have hshift_bound : ∀ t : ℝ, T₀ ≤ t → ∀ δ : ℝ, 0 ≤ δ →
      relPosDist (fun k ↦ U k t) (fun k ↦ U k (t + δ)) ≤
        (2 * η) * Real.exp (-γ * (t - T₀)) := fun t ht δ hδ ↦ by
    let W : Fin N → ℝ → Matrix (Fin d) (Fin d) ℂ := fun k s ↦ U k (δ + s)
    have hW_sol : IsContinuousLoheMatrixSol H κ W := hU.shift hδ
    have hW₀ : ∀ k, W k 0 ∈ Matrix.unitaryGroup (Fin d) ℂ := fun k ↦ by
      dsimp only [W]; rw [add_zero]; exact hU.mem_unitaryGroup hH hU₀ k hδ
    have hW_ball : ∀ s : ℝ, T₀ ≤ s → (fun k ↦ W k s) ∈ closedEnsembleBall η := fun s hs ↦
      mem_closedEnsembleBall_iff.2 (hT₀_ball (δ + s) (by linarith)).le
    have hU_ball : ∀ s : ℝ, T₀ ≤ s → (fun k ↦ U k s) ∈ closedEnsembleBall η := fun s hs ↦
      mem_closedEnsembleBall_iff.2 (hT₀_ball s hs).le
    have hcontr := relPosDist_continuousLohe_contraction hH hκ_pos hU hU₀ hW_sol hW₀
      hT₀_nonneg hη_lt_half hU_ball hW_ball ht
    have hR₀_le : relPosDist (fun k ↦ U k T₀) (fun k ↦ W k T₀) ≤ 2 * η := by
      have h1 := relPosDist_le_add_ensembleDiam
        (fun k ↦ hU.mem_unitaryGroup hH hU₀ k hT₀_nonneg)
        (fun k ↦ hW_sol.mem_unitaryGroup hH hW₀ k hT₀_nonneg)
      have hDU : ensembleDiam (fun k ↦ U k T₀) ≤ η := (hT₀_ball T₀ le_rfl).le
      have hDW : ensembleDiam (fun k ↦ W k T₀) ≤ η := (hT₀_ball (δ + T₀) (by linarith)).le
      linarith
    have hfun_eq : (fun k ↦ W k t) = (fun k ↦ U k (t + δ)) := funext fun k ↦ by
      dsimp only [W]; rw [add_comm]
    rw [hfun_eq] at hcontr
    exact hcontr.trans (mul_le_mul_of_nonneg_right hR₀_le (Real.exp_pos _).le)
  have hη_pos : 0 < η := (cubicAlpha1_two_lt_one_third hDH hκ_54).1.trans hη_mem.1
  have hlim_exists : ∀ i j : Fin N, ∃ L : Matrix (Fin d) (Fin d) ℂ,
      open scoped Matrix.Norms.Frobenius in
      Tendsto (fun t ↦ U i t * (U j t)ᴴ) atTop (𝓝 L) := fun i j ↦ by
    open scoped Matrix.Norms.Frobenius in
    have hcoord : ∀ a b : Fin d,
        ∃ Lab : ℂ, Tendsto (fun t ↦ (U i t * (U j t)ᴴ) a b) atTop (𝓝 Lab) := fun a b ↦ by
      have hcauchy : Cauchy (Filter.map (fun t ↦ (U i t * (U j t)ᴴ) a b) atTop) := by
        rw [Metric.cauchy_iff]
        refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
        have hexp_lim :
            Tendsto (fun t : ℝ ↦ (2 * η) * Real.exp (-γ * (t - T₀))) atTop (𝓝 0) := by
          have heq : (fun t : ℝ ↦ (2 * η) * Real.exp (-γ * (t - T₀))) =
              fun t : ℝ ↦ (2 * η * Real.exp (γ * T₀)) * Real.exp (-γ * t) := by
            ext t; rw [show -γ * (t - T₀) = γ * T₀ + -γ * t by ring, Real.exp_add]; ring
          rw [heq]
          have h1 : Tendsto (fun t : ℝ ↦ Real.exp (-γ * t)) atTop (𝓝 0) :=
            Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
          simpa using h1.const_mul (2 * η * Real.exp (γ * T₀))
        obtain ⟨T₁, hT₁⟩ := (hexp_lim.eventually (Iio_mem_nhds hε)).exists_forall_of_atTop
        let T := max T₀ T₁
        refine ⟨(fun t ↦ (U i t * (U j t)ᴴ) a b) '' Ici T,
          image_mem_map (Ici_mem_atTop T), ?_⟩
        rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
        wlog hle : t₁ ≤ t₂ generalizing t₁ t₂
        · rw [dist_comm]; exact this t₂ ht₂ t₁ ht₁ (le_of_not_ge hle)
        have ht₁_T₀ : T₀ ≤ t₁ := (le_max_left T₀ T₁).trans ht₁
        have hdist_le : dist ((U i t₁ * (U j t₁)ᴴ) a b) ((U i t₂ * (U j t₂)ᴴ) a b) ≤
            frobNorm (U i t₁ * (U j t₁)ᴴ - U i t₂ * (U j t₂)ᴴ) := by
          rw [dist_eq_norm, ← Matrix.sub_apply, frobNorm_eq_norm]
          exact Matrix.norm_apply_le_frobenius_norm _ a b
        have h1 := (frobNorm_relPos_le_relPosDist (fun k ↦ U k t₁)
          (fun k ↦ U k (t₁ + (t₂ - t₁))) i j).trans
          (hshift_bound t₁ ht₁_T₀ (t₂ - t₁) (sub_nonneg.2 hle))
        rw [show t₁ + (t₂ - t₁) = t₂ by ring] at h1
        have h2 : (2 * η) * Real.exp (-γ * (t₁ - T₀)) ≤ (2 * η) * Real.exp (-γ * (T - T₀)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left
            (sub_le_sub_right ht₁ T₀) (by linarith))) (by positivity)
        exact ((hdist_le.trans h1).trans h2).trans_lt (hT₁ T (le_max_right T₀ T₁))
      exact CompleteSpace.complete hcauchy
    choose L hL using hcoord
    exact ⟨L, tendsto_pi_nhds.2 fun a ↦ tendsto_pi_nhds.2 fun b ↦ hL a b⟩
  let L : Fin N → Fin N → Matrix (Fin d) (Fin d) ℂ := fun i j ↦ Classical.choose (hlim_exists i j)
  have hL_tend : open scoped Matrix.Norms.Frobenius in
      ∀ i j, Tendsto (fun t ↦ U i t * (U j t)ᴴ) atTop (𝓝 (L i j)) :=
    fun i j ↦ Classical.choose_spec (hlim_exists i j)
  let C : ℝ := max (2 * η * Real.exp (γ * T₀)) (2 * Real.sqrt d * Real.exp (γ * T₀) + 1)
  have hC_pos : 0 < C := lt_max_of_lt_right (by positivity)
  refine ⟨exhibitsAsymptoticStateLocking_iff.2 (fun i j ↦ ⟨L i j, hL_tend i j⟩),
    L, C, γ, hC_pos, hγ_pos, hL_tend, fun i j t ht ↦ ?_⟩
  open scoped Matrix.Norms.Frobenius in
  rcases le_or_gt T₀ t with ht_ge | ht_lt
  · have hlim_dist :
        Tendsto (fun δ : ℝ ↦ frobNorm (U i t * (U j t)ᴴ - U i (t + δ) * (U j (t + δ))ᴴ))
        atTop (𝓝 (frobNorm (U i t * (U j t)ᴴ - L i j))) := by
      have ht_add : Tendsto (fun δ : ℝ ↦ U i (t + δ) * (U j (t + δ))ᴴ) atTop (𝓝 (L i j)) :=
        (hL_tend i j).comp (tendsto_atTop_add_const_left atTop t tendsto_id)
      simpa only [frobNorm_eq_norm] using (tendsto_const_nhds.sub ht_add).norm
    have hbd_ev : ∀ᶠ δ : ℝ in atTop,
        frobNorm (U i t * (U j t)ᴴ - U i (t + δ) * (U j (t + δ))ᴴ) ≤
          (2 * η) * Real.exp (-γ * (t - T₀)) :=
      eventually_ge_atTop (0 : ℝ) |>.mono fun δ hδ ↦
        (frobNorm_relPos_le_relPosDist _ _ i j).trans (hshift_bound t ht_ge δ hδ)
    have htail : frobNorm (U i t * (U j t)ᴴ - L i j) ≤ (2 * η) * Real.exp (-γ * (t - T₀)) :=
      le_of_tendsto hlim_dist hbd_ev
    have hexp_eq : (2 * η) * Real.exp (-γ * (t - T₀)) =
        (2 * η * Real.exp (γ * T₀)) * Real.exp (-γ * t) := by
      rw [show -γ * (t - T₀) = γ * T₀ + (-γ * t) by ring, Real.exp_add]; ring
    rw [hexp_eq] at htail
    exact htail.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)
  · have hnorm_P : ∀ s ≥ 0, frobNorm (U i s * (U j s)ᴴ) = Real.sqrt d := fun s hs ↦ by
      have hj : (U j s)ᴴ ∈ Matrix.unitaryGroup (Fin d) ℂ := Matrix.mem_unitaryGroup_iff.2
        (by rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]; exact
          (hU.mem_unitaryGroup hH hU₀ j hs).1)
      rw [frobNorm_mul_unitary hj, ← Matrix.mul_one (U i s),
        frobNorm_unitary_mul (hU.mem_unitaryGroup hH hU₀ i hs), frobNorm_one_eq_sqrt]
    have hnorm_L : frobNorm (L i j) = Real.sqrt d := by
      have hlim_n : Tendsto (fun s : ℝ ↦ frobNorm (U i s * (U j s)ᴴ))
          atTop (𝓝 (frobNorm (L i j))) := by
        simpa only [frobNorm_eq_norm] using (hL_tend i j).norm
      exact tendsto_nhds_unique hlim_n
        (tendsto_const_nhds.congr'
          (eventually_ge_atTop (0 : ℝ) |>.mono fun s hs ↦ (hnorm_P s hs).symm))
    have htri : frobNorm (U i t * (U j t)ᴴ - L i j) ≤ 2 * Real.sqrt d := by
      calc frobNorm (U i t * (U j t)ᴴ - L i j)
          ≤ frobNorm (U i t * (U j t)ᴴ) + frobNorm (L i j) := frobNorm_sub_le_add' _ _
        _ = 2 * Real.sqrt d := by rw [hnorm_P t ht, hnorm_L]; ring
    have hexp_ge : Real.exp (-γ * T₀) ≤ Real.exp (-γ * t) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonpos_left ht_lt.le (by linarith))
    have h1 : 2 * Real.sqrt d ≤ (2 * Real.sqrt d * Real.exp (γ * T₀) + 1) * Real.exp (-γ * t) := by
      have hprod : 2 * Real.sqrt d =
          (2 * Real.sqrt d * Real.exp (γ * T₀)) * Real.exp (-γ * T₀) := by
        rw [mul_assoc, ← Real.exp_add, show γ * T₀ + -γ * T₀ = 0 by ring, Real.exp_zero, mul_one]
      have hmul := mul_le_mul_of_nonneg_left hexp_ge
        (by positivity : 0 ≤ 2 * Real.sqrt d * Real.exp (γ * T₀))
      have hexp_pos : 0 ≤ Real.exp (-γ * t) := (Real.exp_pos _).le
      linarith
    exact htri.trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))

private lemma diag2_conjTranspose (x y : ℂ) :
    (Matrix.diagonal ![x, y])ᴴ = Matrix.diagonal ![star x, star y] := by
  ext r c; fin_cases r <;> fin_cases c <;> simp

private lemma diag2_mul (x₁ y₁ x₂ y₂ : ℂ) :
    Matrix.diagonal ![x₁, y₁] * Matrix.diagonal ![x₂, y₂] =
      Matrix.diagonal ![x₁ * x₂, y₁ * y₂] := by
  ext r c; fin_cases r <;> fin_cases c <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma diag2_add (x₁ y₁ x₂ y₂ : ℂ) :
    Matrix.diagonal ![x₁, y₁] + Matrix.diagonal ![x₂, y₂] =
      Matrix.diagonal ![x₁ + x₂, y₁ + y₂] := by
  ext r c; fin_cases r <;> fin_cases c <;> simp

private lemma diag2_sub (x₁ y₁ x₂ y₂ : ℂ) :
    Matrix.diagonal ![x₁, y₁] - Matrix.diagonal ![x₂, y₂] =
      Matrix.diagonal ![x₁ - x₂, y₁ - y₂] := by
  ext r c; fin_cases r <;> fin_cases c <;> simp

private lemma diag2_smul (c x y : ℂ) :
    c • Matrix.diagonal ![x, y] = Matrix.diagonal ![c * x, c * y] := by
  ext r c'; fin_cases r <;> fin_cases c' <;> simp

private lemma diag2_one : Matrix.diagonal ![(1 : ℂ), 1] = 1 := by
  ext r c; fin_cases r <;> fin_cases c <;> simp

private lemma diag2_zero : Matrix.diagonal ![(0 : ℂ), 0] = 0 := by
  ext r c; fin_cases r <;> fin_cases c <;> simp

private lemma diag2_neg (x y : ℂ) :
    -Matrix.diagonal ![x, y] = Matrix.diagonal ![-x, -y] := by
  ext r c; fin_cases r <;> fin_cases c <;> simp

private lemma diag2_trace (x y : ℂ) : (Matrix.diagonal ![x, y]).trace = x + y := by
  simp [Matrix.trace, Fin.sum_univ_two]

/-- Explicit `d = 2, N = 2` stationary locked non-vacuity witness for Proposition 2.3(ii):
diagonal Pythagorean unitary matrices `U_0^* = \mathrm{diag}(a - b\mathrm{i}, a + b\mathrm{i})`,
`U_1^* = (U_0^*)ᴴ` (`a = 399/401, b = 40/401`), `H_0 = -H_1 = \mathrm{diag}(ab, -ab)`,
`\kappa = 1, \kappa_e = 19/20`, satisfying all Proposition 2.3(ii) hypotheses
as well as `IsLockedState` and `ExhibitsAsymptoticStateLocking`. -/
theorem exists_continuousLohe_prop22_witness :
    ∃ (H : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (κ κ_e : ℝ)
      (U : Fin 2 → ℝ → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ k, (H k).IsHermitian) ∧ 0 < ensembleDiam H ∧
      (54 / 17 : ℝ) * ensembleDiam H < κ_e ∧ κ_e < κ ∧
      IsContinuousLoheMatrixSol H κ U ∧
      (∀ k, U k 0 ∈ Matrix.unitaryGroup (Fin 2) ℂ) ∧
      (fun k ↦ U k 0) ∈ ensembleBall (cubicAlpha2 2 (2 * ensembleDiam H / κ_e)) ∧
      IsLockedState U ∧ ExhibitsAsymptoticStateLocking U := by
  let a : ℝ := 399 / 401
  let b : ℝ := 40 / 401
  let z : ℂ := ⟨a, -b⟩
  let U₀ : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
    ![Matrix.diagonal ![z, star z], Matrix.diagonal ![star z, z]]
  let H₀ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![(a * b : ℂ), -(a * b : ℂ)]
  let H : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![H₀, -H₀]
  let U : Fin 2 → ℝ → Matrix (Fin 2) (Fin 2) ℂ := fun i _ ↦ U₀ i
  have hpyth : a ^ 2 + b ^ 2 = 1 := by dsimp only [a, b]; norm_num
  have hzz : z * star z = 1 := by
    apply Complex.ext <;> simp [z, Complex.mul_re, Complex.mul_im] <;> linarith
  have hzz' : star z * z = 1 := by rw [mul_comm]; exact hzz
  have hss : star z * star (star z) = 1 := by rw [star_star]; exact hzz'
  have hH₀_herm : H₀.IsHermitian := by
    rw [Matrix.IsHermitian]
    dsimp only [H₀]
    rw [diag2_conjTranspose]
    simp
  have hH : ∀ k, (H k).IsHermitian := fun k ↦ by
    fin_cases k
    · exact hH₀_herm
    · change (-H₀).IsHermitian
      rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hH₀_herm.eq]
  have hdiag_u : ∀ {x y : ℂ}, x * star x = 1 → y * star y = 1 →
      Matrix.diagonal ![x, y] ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun {x y} hx hy ↦ by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, diag2_conjTranspose, diag2_mul,
      hx, hy, diag2_one]
  have hU₀ : ∀ k, U k 0 ∈ Matrix.unitaryGroup (Fin 2) ℂ := fun k ↦ by
    fin_cases k
    · exact hdiag_u hzz hss
    · exact hdiag_u hss hzz
  have hz2 : star z * star z - z * z = 4 * ((a * b : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [z, Complex.mul_re, Complex.mul_im]; ring
  have hz2' : z * z - star z * star z = -(4 * ((a * b : ℝ) : ℂ) * Complex.I) := by
    rw [← neg_sub, hz2]
  have hΔ0 : skewCoupling U₀ 0 = Matrix.diagonal ![((a * b : ℝ) : ℂ) * Complex.I,
      -((a * b : ℝ) : ℂ) * Complex.I] := by
    rw [skewCoupling_eq_sum, Fin.sum_univ_two, sub_self, zero_add]
    change ((2 * (2 : ℂ))⁻¹) •
        (Matrix.diagonal ![star z, z] * (Matrix.diagonal ![z, star z])ᴴ -
          Matrix.diagonal ![z, star z] * (Matrix.diagonal ![star z, z])ᴴ) = _
    rw [diag2_conjTranspose, diag2_conjTranspose, star_star, diag2_mul, diag2_mul, diag2_sub,
      hz2, hz2', diag2_smul]
    congr 1; ext i; fin_cases i <;> dsimp <;> ring
  have hΔ1 : skewCoupling U₀ 1 = -Matrix.diagonal ![((a * b : ℝ) : ℂ) * Complex.I,
      -((a * b : ℝ) : ℂ) * Complex.I] := by
    rw [← hΔ0, skewCoupling_eq_sum, skewCoupling_eq_sum, Fin.sum_univ_two, Fin.sum_univ_two,
      sub_self, sub_self, zero_add, add_zero, ← neg_sub (U₀ 1 * (U₀ 0)ᴴ), smul_neg]
  have hsol : IsContinuousLoheMatrixSol H 1 U := by
    open scoped Matrix.Norms.Frobenius in
    refine isContinuousLoheMatrixSol_iff.2 ⟨fun _ ↦ continuousOn_const, fun i t _ ↦ ?_⟩
    have hcoeff : -(Complex.I) • H i + ((1 : ℝ) : ℂ) • skewCoupling U₀ i = 0 := by
      fin_cases i
      · change -(Complex.I) • H₀ + ((1 : ℝ) : ℂ) • skewCoupling U₀ 0 = 0
        rw [Complex.ofReal_one, one_smul, hΔ0]
        dsimp only [H₀]
        rw [neg_smul, diag2_smul, diag2_neg, diag2_add, Complex.ofReal_mul]
        have he1 : -(Complex.I * ((a : ℂ) * (b : ℂ))) + (a : ℂ) * (b : ℂ) * Complex.I = 0 := by
          ring
        have he2 :
            -(Complex.I * -((a : ℂ) * (b : ℂ))) + -((a : ℂ) * (b : ℂ)) * Complex.I = 0 := by
          ring
        rw [show ![-(Complex.I * ((a : ℂ) * (b : ℂ))) + (a : ℂ) * (b : ℂ) * Complex.I,
          -(Complex.I * -((a : ℂ) * (b : ℂ))) + -((a : ℂ) * (b : ℂ)) * Complex.I] = ![(0 : ℂ), 0]
          from by ext k; fin_cases k <;> assumption]
        exact diag2_zero
      · change -(Complex.I) • (-H₀) + ((1 : ℝ) : ℂ) • skewCoupling U₀ 1 = 0
        rw [Complex.ofReal_one, one_smul, hΔ1, smul_neg, neg_smul, neg_neg]
        dsimp only [H₀]
        rw [diag2_smul, diag2_neg, diag2_add, Complex.ofReal_mul]
        have he1 : Complex.I * ((a : ℂ) * (b : ℂ)) + -((a : ℂ) * (b : ℂ) * Complex.I) = 0 := by
          ring
        have he2 :
            Complex.I * -((a : ℂ) * (b : ℂ)) + -(-((a : ℂ) * (b : ℂ)) * Complex.I) = 0 := by
          ring
        rw [show ![Complex.I * ((a : ℂ) * (b : ℂ)) + -((a : ℂ) * (b : ℂ) * Complex.I),
          Complex.I * -((a : ℂ) * (b : ℂ)) + -(-((a : ℂ) * (b : ℂ)) * Complex.I)] = ![(0 : ℂ), 0]
          from by ext k; fin_cases k <;> assumption]
        exact diag2_zero
    have hrhs : (-(Complex.I) • H i +
        ((1 : ℝ) : ℂ) • skewCoupling (fun k ↦ U k t) i) * U i t = 0 := by
      have hU_eq : (fun k ↦ U k t) = U₀ := rfl
      rw [hU_eq, hcoeff, Matrix.zero_mul]
    rw [hrhs]; exact hasDerivAt_const t (U₀ i)
  have hH01 : frobNorm (H 0 - H 1) ^ 2 = 8 * (a * b) ^ 2 := by
    have hdiff : H 0 - H 1 =
        Matrix.diagonal ![((2 * (a * b) : ℝ) : ℂ), -((2 * (a * b) : ℝ) : ℂ)] := by
      change H₀ - (-H₀) = _
      rw [sub_neg_eq_add]
      dsimp only [H₀]
      rw [diag2_add]
      congr 1; ext k; fin_cases k <;> dsimp <;> push_cast <;> ring
    rw [frobNorm_sq_eq_re_trace_conjTranspose_mul, hdiff, diag2_conjTranspose, diag2_mul,
      diag2_trace]
    simp only [Complex.star_def, map_neg, Complex.conj_ofReal, neg_mul_neg,
      ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re]
    ring
  have hDH_sq : ensembleDiam H ^ 2 = 8 * (a * b) ^ 2 := by
    have h01 : frobNorm (H 0 - H 1) ≤ ensembleDiam H := frobNorm_sub_le_ensembleDiam H 0 1
    have hle : ensembleDiam H ≤ frobNorm (H 0 - H 1) := by
      rw [ensembleDiam_le_iff]; intro i j; fin_cases i <;> fin_cases j <;> dsimp only
      · rw [sub_self, frobNorm_zero]; exact frobNorm_nonneg _
      · exact le_rfl
      · rw [frobNorm_sub_rev]; exact le_rfl
      · rw [sub_self, frobNorm_zero]; exact frobNorm_nonneg _
    rw [le_antisymm hle h01, hH01]
  have hDH_pos : 0 < ensembleDiam H := by
    have hsq_pos : 0 < ensembleDiam H ^ 2 := by rw [hDH_sq]; dsimp only [a, b]; norm_num
    nlinarith [ensembleDiam_nonneg H]
  have hκ_e_lb : (54 / 17 : ℝ) * ensembleDiam H < 19 / 20 := by
    have hsq_lt : ((54 / 17 : ℝ) * ensembleDiam H) ^ 2 < (19 / 20 : ℝ) ^ 2 := by
      rw [mul_pow, hDH_sq]; dsimp only [a, b]; norm_num
    exact (sq_lt_sq₀ (by positivity) (by norm_num)).1 hsq_lt
  have hκ_e_adm : 2 * ensembleDiam H / (19 / 20 : ℝ) < 2 * (2 / 3 : ℝ) ^ ((3 : ℝ) / 2) :=
    (show 2 * ensembleDiam H / (19 / 20 : ℝ) < 17 / 27 by linarith).trans
      seventeen_div_27_lt_two_mul_rpow
  have hU01_sq : frobNorm (U 0 0 - U 1 0) ^ 2 = 8 * b ^ 2 := by
    have hdiff : U 0 0 - U 1 0 = Matrix.diagonal ![z - star z, star z - z] := by
      change Matrix.diagonal ![z, star z] - Matrix.diagonal ![star z, z] = _
      exact diag2_sub _ _ _ _
    have hzz_diff : ((star z - z) * (z - star z)).re = 4 * b ^ 2 := by
      simp [z, Complex.mul_re]; ring
    have hzz_diff' : ((z - star z) * (star z - z)).re = 4 * b ^ 2 := by
      rw [mul_comm]; exact hzz_diff
    rw [frobNorm_sq_eq_re_trace_conjTranspose_mul, hdiff, diag2_conjTranspose, diag2_mul,
      diag2_trace, star_sub, star_sub, star_star, Complex.add_re, hzz_diff, hzz_diff']
    ring
  have hDU₀_lt : ensembleDiam (fun k ↦ U k 0) < Real.sqrt (2 / 3) := by
    have hle : ensembleDiam (fun k ↦ U k 0) ≤ frobNorm (U 0 0 - U 1 0) := by
      rw [ensembleDiam_le_iff]; intro i j; fin_cases i <;> fin_cases j <;> dsimp only
      · rw [sub_self, frobNorm_zero]; exact frobNorm_nonneg _
      · exact le_rfl
      · rw [frobNorm_sub_rev]; exact le_rfl
      · rw [sub_self, frobNorm_zero]; exact frobNorm_nonneg _
    have hsq_lt : frobNorm (U 0 0 - U 1 0) ^ 2 < 2 / 3 := by
      rw [hU01_sq]; dsimp only [b]; norm_num
    have hlt_sqrt : frobNorm (U 0 0 - U 1 0) < Real.sqrt (2 / 3) := by
      rw [← Real.sqrt_sq (frobNorm_nonneg _)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
    exact hle.trans_lt hlt_sqrt
  have hinit : (fun k ↦ U k 0) ∈ ensembleBall (cubicAlpha2 2 (2 * ensembleDiam H / (19 / 20))) :=
    mem_ensembleBall_iff.2 (hDU₀_lt.trans (sqrt_div_three_lt_cubicAlpha2 two_pos (by positivity)
      hκ_e_adm))
  have hlocked : IsLockedState U := isLockedState_iff.2 fun i j t _ ↦ rfl
  have hasymp : ExhibitsAsymptoticStateLocking U :=
    exhibitsAsymptoticStateLocking_iff.2 fun i j ↦ ⟨U₀ i * (U₀ j)ᴴ, tendsto_const_nhds⟩
  exact ⟨H, 1, 19 / 20, U, hH, hDH_pos, hκ_e_lb, by norm_num, hsol, hU₀, hinit, hlocked, hasymp⟩

end Proposition22

end Papers.arxiv_2110_12366
