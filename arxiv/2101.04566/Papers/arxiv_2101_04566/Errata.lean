module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Du, M. Monir Uddin, A. Mostakim Fony,
   Md. Tanzim Hossain, and Mohammaed Sahadat-Hossain, "Frequency Limited H_2 Optimal Model
   Reduction of Large-Scale Sparse Dynamical Systems", arXiv:2101.04566 (v1),
   https://arxiv.org/abs/2101.04566. Original paper copyright (c) 2021 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_04566.FilterLimits
public import Papers.arxiv_2101_04566.FrequencyLimited
public import Papers.arxiv_2101_04566.Index1Equivalence
public import Papers.arxiv_2101_04566.InfiniteHorizon
public import Papers.arxiv_2101_04566.PlancherelGramians
public import Papers.arxiv_2101_04566.SylvesterSolvers
public import Papers.arxiv_2101_04566.TSIA

import PaperLib.Analysis.ODE.RouthHurwitz
import Mathlib.Topology.Instances.Matrix

/-!
# Source Discrepancy Counterexamples and Joint Non-Vacuity Witness (`arXiv:2101.04566v1`)

This module provides compiling Lean 4 counterexamples on genuine, non-degenerate Hurwitz-stable
generalized and index-1 LTI realizations (satisfying all standing assumptions of
`arXiv:2101.04566v1`) witnessing the eight mathematical discrepancies documented in
`README.md#formalization-notes`, together with an end-to-end joint non-vacuity witness showing
that the repaired definitions and theorems across all modules are jointly inhabited on a concrete
non-identity Hurwitz-stable index-1 dynamical system:

1. **Erratum 1 (`erratum_trace_cross_sign`)**: in \eqref{eq:gensys:eerrex}, the controllability
   trace formula prints $+2\,\mathrm{tr}(C M \hat C^\mathsf{T})$ instead of
   $-2\,\mathrm{tr}(C M \hat C^\mathsf{T})$.
2. **Erratum 2 (`erratum_wilson_E_inv_mismatch`)**: in \eqref{eq:gensys:wilsoncondition2} and
   \eqref{eq:gensys:reducedmatrices}, with $E = 2 I_2 \ne I_2$, $\hat Q \hat B + N^\mathsf{T}
   E^{-1} B = 0$ and $W^\mathsf{T} E^{-1} A V$ disagree with the unscaled Sylvester equations and
   exact Wilson stationarity.
3. **Erratum 3 (`erratum_gramian_integrand_missing_inv`)**: in lines 106--110 and
   \eqref{eq:sec:flmor:flgram}, the right factor in $P_\omega$ and $Q_\omega$ omits the inverse
   and conjugate sign.
4. **Erratum 4 (`erratum_fl_obs_lyap_transpose`)**: in
   \eqref{eq:flmor:splitedlyap4}--\eqref{eq:flmor:splitedlyap6} and \eqref{eq:flmor:alg:se2}, the
   observability block equations omit transposes on $A, E, \hat A$ and print
   $+C_\omega^* C^\mathsf{T} \hat C$ instead of $-C_\omega^* C^\mathsf{T} \hat C$.
5. **Erratum 5 (`erratum_index1_J2_missing_E1_inv`)**: in \eqref{eq:rmat4dae}, defining
   $\hat J_2 = W^\mathsf{T} J_2$ without $E_1^{-1}$ makes $\hat J_1 - \hat J_2 J_4^{-1} \hat J_3$
   differ from $W^\mathsf{T} E_1^{-1} (J_1 - J_2 J_4^{-1} J_3) V$ whenever $E_1 \ne I_{n_1}$.
6. **Erratum 6 (`erratum_schur_transpose_mismatch`)**: in Algorithms 3 and 4, step 1 computes the
   Schur decomposition of $\hat A = Q S Q^*$ instead of $\hat A^\mathsf{T} = Q S Q^*$ for
   \eqref{eq:sgse:gsylv_sol}.
7. **Erratum 7 (`erratum_fl_filter_log_sign_and_order`)**: in Section 3 lines 286--287 and 309--310
   and Algorithm 4 lines 522--523, the printed logarithm filter formulas conjugate $B_\omega$ and
   $\hat B_\omega$ on asymmetric frequency bands such as $[0, 1]$.
8. **Erratum 8 (`erratum_fl_tsia_fixedPoint_not_wilson`)**: in Section 3 lines 340--345 and
   Algorithm 2 (``), an exact fixed point `flTsiaStep sys red (-1) 1 =
   red` of a Hurwitz-stable $2 \times 2$ standard LTI realization ($E = I_2$) and minimal
   Hurwitz-stable $1 \times 1$ reduced model on $[-1, 1]$ has $\hat P_\omega = \frac{36}{35} I_1
   \ne I_1$ and fails `IsHermitianWilsonStationary` when filter intertwining does not hold.
9. **Joint intended-domain non-vacuity witness (`joint_index1_flmor_witness`)**: concrete
   non-identity Hurwitz-stable index-1 realization ($n_1 = 2, n_2 = 1$) and reduced model ($r = 1$)
   simultaneously satisfying all repaired theorems.

## Main declarations

* `Papers.arxiv_2101_04566.erratum_trace_cross_sign`
* `Papers.arxiv_2101_04566.erratum_wilson_E_inv_mismatch`
* `Papers.arxiv_2101_04566.erratum_gramian_integrand_missing_inv`
* `Papers.arxiv_2101_04566.erratum_fl_obs_lyap_transpose`
* `Papers.arxiv_2101_04566.erratum_index1_J2_missing_E1_inv`
* `Papers.arxiv_2101_04566.erratum_schur_transpose_mismatch`
* `Papers.arxiv_2101_04566.erratum_fl_filter_log_sign_and_order`
* `Papers.arxiv_2101_04566.erratum_fl_tsia_fixedPoint_not_wilson`
* `Papers.arxiv_2101_04566.joint_index1_flmor_witness`

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2101_04566

open Matrix
open scoped Matrix

/-- Counterexample to the $+2\,\mathrm{tr}(C M \hat C^\mathsf{T})$ sign in the controllability
squared-error trace formula: for identical Hurwitz-stable $2 \times 2$ full and reduced
realizations $E = I_2$, $A = \hat A = -I_2$, $B = \hat B = I_2$, $C = \hat C = I_2$, the unique
error Lyapunov solution has $P = M = \hat P = \frac{1}{2} I_2$, giving
$\mathrm{tr}(C_\Xi P_\Xi C_\Xi^\mathsf{T}) = 0$ (matching $G - \hat G = 0$), whereas the printed
expression $\mathrm{tr}(C P C^\mathsf{T}) + \mathrm{tr}(\hat C \hat P \hat C^\mathsf{T})
+ 2\,\mathrm{tr}(C M \hat C^\mathsf{T})$ equals $4 \ne 0$. -/
theorem erratum_trace_cross_sign :
    let sys : DescriptorRealization (Fin 2) (Fin 2) (Fin 2) ℝ :=
      ⟨1, -1, 1, 1, 0⟩
    let P : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let ξ := sys.errorRealization (DescriptorRealization.std (-1) 1 1 0)
    let Pξ := fromBlocks P P Pᵀ P
    IsUnit sys.E ∧
      ξ.A * Pξ * ξ.Eᵀ + ξ.E * Pξ * ξ.Aᵀ + ξ.B * ξ.Bᵀ = 0 ∧
      (ξ.C * Pξ * ξ.Cᵀ).trace = 0 ∧
      (sys.C * P * sys.Cᵀ).trace + (1 * P * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ).trace +
        2 * (sys.C * P * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ).trace = 4 := by
  intro sys P ξ Pξ
  refine ⟨isUnit_one, ?_, ?_, ?_⟩
  · refine (errorRealization_ctrlLyap_iff sys (-1) 1 1 0 P P P).mpr ?_
    refine ⟨?_, ?_, ?_⟩ <;>
      (ext i j; fin_cases i <;> fin_cases j <;> simp [sys, P] <;> norm_num)
  · rw [trace_errorRealization_ctrl sys (-1) 1 1 0 P P P]
    simp only [sys, P, Matrix.one_mul, Matrix.mul_one, transpose_one, trace_smul, trace_one,
      Fintype.card_fin, smul_eq_mul]
    norm_num
  · simp only [sys, P, Matrix.one_mul, Matrix.mul_one, transpose_one, trace_smul, trace_one,
      Fintype.card_fin, smul_eq_mul]
    norm_num

/-- Counterexample to the extraneous $E^{-1}$ factor in the generalized Wilson input stationarity
condition and reduced state matrix: for the Hurwitz-stable generalized realization $E = 2 I_2$,
$A = -2 I_2$, $B = 2 I_2$, $C = I_2$ and exact reduced realization $\hat A = -I_2$, $\hat B = I_2$,
$\hat C = I_2$ ($G(s) = \hat G(s) = (s + 1)^{-1} I_2$), the unique Lyapunov and Sylvester
solutions $\hat P = \hat Q = \frac{1}{2} I_2$, $M = \frac{1}{2} I_2$, $N = -\frac{1}{4} I_2$
satisfy `IsWilsonStationary` and yield $V = I_2$, $W^\mathsf{T} = \frac{1}{2} I_2$ with
$W^\mathsf{T} E V = I_2$ and $\hat A = W^\mathsf{T} A V$, whereas $\hat Q \hat B +
N^\mathsf{T} E^{-1} B = \frac{1}{4} I_2 \ne 0$ and $W^\mathsf{T} E^{-1} A V = -\frac{1}{2} I_2
\ne \hat A$. -/
theorem erratum_wilson_E_inv_mismatch :
    let sys : DescriptorRealization (Fin 2) (Fin 2) (Fin 2) ℝ :=
      ⟨(2 : ℝ) • 1, (-2 : ℝ) • 1, (2 : ℝ) • 1, 1, 0⟩
    let Ahat : Matrix (Fin 2) (Fin 2) ℝ := -1
    let Bhat : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Chat : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Phat : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let Qhat : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let M : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let N : Matrix (Fin 2) (Fin 2) ℝ := (-1 / 4 : ℝ) • 1
    IsUnit sys.E ∧
      IsWilsonStationary sys Bhat Chat Phat Qhat M N ∧
      (wilsonLeftProj N Qhat)ᵀ * sys.E * wilsonRightProj M Phat = 1 ∧
      (wilsonLeftProj N Qhat)ᵀ * sys.A * wilsonRightProj M Phat = Ahat ∧
      Qhat * Bhat + Nᵀ * sys.E⁻¹ * sys.B ≠ 0 ∧
      (wilsonLeftProj N Qhat)ᵀ * sys.E⁻¹ * sys.A * wilsonRightProj M Phat ≠ Ahat := by
  intro sys Ahat Bhat Chat Phat Qhat M N
  have hE : IsUnit sys.E := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_fin_two]
    norm_num [sys]
  have hEinv : sys.E⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [sys]
  have hPinv : Phat⁻¹ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [Phat]
  have hQinv : Qhat⁻¹ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := hPinv
  have hW : IsWilsonStationary sys Bhat Chat Phat Qhat M N := by
    rw [isWilsonStationary_iff]
    refine ⟨?_, ?_, ?_⟩ <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [sys, Bhat, Chat, Phat, Qhat, M, N] <;> norm_num)
  refine ⟨hE, hW, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [transpose_wilsonLeftProj, wilsonRightProj_def, hPinv, hQinv, sys, M, N] <;> norm_num
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [transpose_wilsonLeftProj, wilsonRightProj_def, hPinv, hQinv, sys, Ahat, M, N] <;>
      norm_num
  · intro h0
    have h00 := congrFun (congrFun h0 0) 0
    simp [hEinv, sys, Bhat, Qhat, N] at h00
    norm_num at h00
  · intro heq
    have h00 := congrFun (congrFun heq 0) 0
    simp only [transpose_wilsonLeftProj, wilsonRightProj_def, hPinv, hQinv, hEinv, sys, Ahat, M,
      N, Matrix.mul_smul, Matrix.mul_one, transpose_smul, transpose_one, smul_smul,
      Matrix.neg_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul] at h00
    norm_num at h00

/-- Counterexample to omitting the inverse and conjugate sign on the right resolvent factor in the
frequency-domain Gramian integrands: on the Hurwitz-stable $2 \times 2$ realization $E = I_2$,
$A = -I_2$, $B = I_2$ at frequency $\nu = 1$, the true Gramian integrand
$(\imath \nu E - A)^{-1} B B^\mathrm{H} ((\imath \nu E - A)^{-1})^\mathrm{H}$ equals
$\frac{1}{2} I_2$, whereas $(\imath \nu E - A)^{-1} B B^\mathsf{T}
(\imath \nu E^\mathsf{T} - A^\mathsf{T})$ equals $I_2 \ne \frac{1}{2} I_2$. -/
theorem erratum_gramian_integrand_missing_inv :
    let E : Matrix (Fin 2) (Fin 2) ℂ := 1
    let A : Matrix (Fin 2) (Fin 2) ℂ := -1
    let B : Matrix (Fin 2) (Fin 2) ℂ := 1
    let R : Matrix (Fin 2) (Fin 2) ℂ := ((Complex.I * (1 : ℂ)) • E - A)⁻¹
    R * (B * Bᴴ) * Rᴴ ≠ R * (B * Bᵀ) * ((Complex.I * (1 : ℂ)) • Eᵀ - Aᵀ) := by
  intro E A B R
  have hR : R = ((1 / 2 : ℂ) - (1 / 2 : ℂ) * Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; by_cases hij : i = j
    · subst hij
      simp only [E, A, mul_one, one_div, Algebra.mul_smul_comm, Matrix.smul_apply,
        Matrix.add_apply, smul_eq_mul, one_apply_eq, sub_neg_eq_add]
      ring_nf; simp only [Complex.I_sq]; ring
    · simp [E, A, Matrix.add_apply, Matrix.smul_apply, hij]
  intro heq
  have hlhs : (R * (B * Bᴴ) * Rᴴ) 0 0 = (1 / 2 : ℂ) := by
    rw [hR]; simp only [B, conjTranspose_one, Matrix.mul_one, conjTranspose_smul, Matrix.mul_smul,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, star_sub, star_mul',
      Complex.star_def, Complex.conj_I, map_div₀, map_one, map_ofNat]
    ring_nf; simp [Complex.I_sq]; norm_num
  have hrhs : (R * (B * Bᵀ) * ((Complex.I * (1 : ℂ)) • Eᵀ - Aᵀ)) 0 0 = (1 : ℂ) := by
    rw [hR]; simp only [E, A, B, transpose_one, transpose_neg, sub_neg_eq_add, mul_one,
      Matrix.mul_add, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul]
    ring_nf; simp [Complex.I_sq]; norm_num
  have h00 : (1 / 2 : ℂ) = 1 := hlhs ▸ hrhs ▸ congrFun (congrFun heq 0) 0
  norm_num at h00

/-- Counterexample to the omitted transposes and flipped cross-term sign in the frequency-limited
observability block equations: on the non-symmetric Hurwitz-stable $2 \times 2$ realization
$E = I_2$, $A = \begin{bmatrix} -1 & 2 \\ 0 & -2 \end{bmatrix}$, $C = [1, 0]$, $\hat A = (-1)$,
$\hat C = (1)$, $C_\omega = \frac{1}{2} I_2$, $\hat C_\omega = (\frac{1}{2})$, the exact
observability block equation $A^\mathsf{T} N_\omega + E^\mathsf{T} N_\omega \hat A
- C_\omega^\mathsf{T} C^\mathsf{T} \hat C - C^\mathsf{T} \hat C \hat C_\omega = 0$ has unique
solution $N_\omega = \binom{-1/2}{-1/3}$, whereas $A N_\omega + E N_\omega \hat A^\mathsf{T}
+ C_\omega^\mathsf{T} C^\mathsf{T} \hat C - C^\mathsf{T} \hat C \hat C_\omega \ne 0$. -/
theorem erratum_fl_obs_lyap_transpose :
    let E : Matrix (Fin 2) (Fin 2) ℝ := 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then -1 else if i = 0 ∧ j = 1 then 2 else if i = 1 ∧ j = 1 then -2 else 0
    let C : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0
    let Ahat : Matrix (Fin 1) (Fin 1) ℝ := -1; let Chat : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Cω : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let Chatω : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let Nω : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then -1 / 2 else -1 / 3
    Aᵀ * Nω + Eᵀ * Nω * Ahat - Cωᵀ * (Cᵀ * Chat) - (Cᵀ * Chat) * Chatω = 0 ∧
      A * Nω + E * Nω * Ahatᵀ + Cωᵀ * (Cᵀ * Chat) - (Cᵀ * Chat) * Chatω ≠ 0 := by
  intro E A C Ahat Chat Cω Chatω Nω; constructor
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [E, A, C, Ahat, Chat, Cω, Chatω, Nω, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  · intro h0; have h00 := congrFun (congrFun h0 0) 0
    simp [E, A, C, Ahat, Chat, Cω, Chatω, Nω, Matrix.mul_apply, Fin.sum_univ_two] at h00
    norm_num at h00

/-- Counterexample to omitting $E_1^{-1}$ from $\hat J_2$ in structured index-1 reduction: for an
index-1 realization with $E_1 = 2 I_2$, $J_1 = -I_2$, $J_2 = \binom{1}{0}$, $J_3 = [1, 0]$,
$J_4 = (1)$ and projection bases $W = V = \binom{1}{0}$ ($W^\mathsf{T} V = I_1$), the projected
reduced state matrix $W^\mathsf{T} E_1^{-1} (J_1 - J_2 J_4^{-1} J_3) V$ equals $(-1)$ (matching
`(sys.reducedRealization W V).A`), whereas omitting $E_1^{-1}$ from $\hat J_2 = W^\mathsf{T} J_2$
yields $\hat J_1 - (W^\mathsf{T} J_2) J_4^{-1} (J_3 V) = (-3/2) \ne (-1)$. -/
theorem erratum_index1_J2_missing_E1_inv :
    let sys : Index1Realization (Fin 2) (Fin 1) (Fin 1) (Fin 1) ℝ :=
      { E₁ := (2 : ℝ) • 1, J₁ := -1, J₂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0,
        J₃ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0, J₄ := 1,
        B₁ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0, B₂ := 0,
        C₁ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0, C₂ := 0, Dₐ := 0 }
    let W : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let V : Matrix (Fin 2) (Fin 1) ℝ := W
    IsUnit sys.E₁ ∧ IsUnit sys.J₄ ∧ Wᵀ * V = 1 ∧
      (sys.reducedRealization W V).A = Wᵀ * sys.toGenRealization.E⁻¹ * sys.toGenRealization.A * V ∧
      Wᵀ * sys.E₁⁻¹ * sys.J₁ * V - (Wᵀ * sys.J₂) * sys.J₄⁻¹ * (sys.J₃ * V) ≠
        Wᵀ * sys.toGenRealization.E⁻¹ * sys.toGenRealization.A * V := by
  intro sys W V
  have hE₁ : IsUnit sys.E₁ := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_fin_two]; norm_num [sys]
  have hE₁_inv : sys.E₁⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i <;> fin_cases j <;> simp [sys]
  have hWV : Wᵀ * V = 1 := by ext i j; fin_cases i; fin_cases j; simp [W, V, Matrix.mul_apply]
  refine ⟨hE₁, isUnit_one, hWV, by rw [Index1Realization.reducedRealization_eq_projected]; rfl, ?_⟩
  intro heq; have h00 := congrFun (congrFun heq 0) 0
  simp [hE₁_inv, sys, W, V, Matrix.mul_apply] at h00; norm_num at h00

/-- Counterexample to taking the Schur factorization of $\hat A$ instead of $\hat A^\mathsf{T}$ in
the semi-generalized Sylvester solver: for $E = I_2$, $A = -I_2$, upper-triangular non-symmetric
$\hat A = \begin{bmatrix} -1 & 1 \\ 0 & -2 \end{bmatrix}$, and $F = I_2$, solving with the
upper-triangular factor $S = \hat A$ produces $X$ satisfying $A X + E X \hat A + F = 0$, which
fails to solve $A X + E X \hat A^\mathsf{T} + F = 0$. -/
theorem erratum_schur_transpose_mismatch :
    let E : Matrix (Fin 2) (Fin 2) ℝ := 1; let A : Matrix (Fin 2) (Fin 2) ℝ := -1
    let Ahat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then -1 else if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 1 then -2 else 0
    let F : Matrix (Fin 2) (Fin 2) ℝ := 1
    let X : Matrix (Fin 2) (Fin 2) ℝ := semiGenSylvesterTriSolve A E Ahat F
    Ahat.IsUpperTriangular ∧ (∀ j : Fin 2, IsUnit (A + Ahat j j • E)) ∧
      A * X + E * X * Ahat + F = 0 ∧ A * X + E * X * Ahatᵀ + F ≠ 0 := by
  intro E A Ahat F X
  have hS : Ahat.IsUpperTriangular := fun i j hij ↦ by
    change j < i at hij; fin_cases i <;> fin_cases j <;> simp_all [Ahat]
  have hunit : ∀ j : Fin 2, IsUnit (A + Ahat j j • E) := fun j ↦ by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_fin_two]
    fin_cases j <;> norm_num [A, E, Ahat]
  have hsol : A * X + E * X * Ahat + F = 0 := semiGenSylvesterTriSolve_spec A E hS hunit F
  have hXval : X = Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then 1 / 2 else if i = 0 ∧ j = 1 then 1 / 6
      else if i = 1 ∧ j = 1 then 1 / 3 else 0 := by
    refine (eq_semiGenSylvesterTriSolve_of_eq_zero A E hS hunit ?_).symm
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, E, Ahat, F, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  refine ⟨hS, hunit, hsol, fun hT ↦ ?_⟩
  have h01 := congrFun (congrFun hT 0) 1; rw [hXval] at h01
  simp [A, E, Ahat, F, Matrix.mul_apply] at h01; norm_num at h01

private lemma cdiv_two_pi_re : (Complex.I / (2 * (Real.pi : ℂ))).re = 0 := by
  have h : (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [h, Complex.div_ofReal_re, Complex.I_re, zero_div]

private lemma cdiv_two_pi_im : (Complex.I / (2 * (Real.pi : ℂ))).im = 1 / (2 * Real.pi) := by
  have h : (2 : ℂ) * (Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  rw [h, Complex.div_ofReal_im, Complex.I_im]

/-- Counterexample to the prefactor sign and pencil sign in the printed complex-logarithm filter
formulas: for the Hurwitz-stable $2 \times 2$ full pencil $(E, A) = (I_2, -I_2)$ and reduced state
matrix $\hat A = -2 I_2$ with $B = \hat B = I_2$ on the asymmetric frequency interval
$[\omega_1, \omega_2] = [0, 1]$, the true filter integral `Bω := freqLimitedFilterLeft E A 0 1`
equals $-\frac{\imath}{2\pi}\log(1 + \imath) I_2$, whereas the printed formula
$+\frac{\imath}{2\pi}\ln((A + \imath\omega_2 E)(A + \imath\omega_1 E)^{-1})$ evaluates to
$+\frac{\imath}{2\pi}\log(1 - \imath) I_2 \ne B_\omega$; moreover, the unique cross-Gramian
solution $M_\omega$ of $A M_\omega + E M_\omega \hat A^\mathrm{H} + B_\omega B \hat B^\mathrm{H} +
B \hat B^\mathrm{H} \hat B_\omega^\mathrm{H} = 0$ produces a nonzero residual when $(B_\omega,
\hat B_\omega)$ are replaced by the printed logarithm formulas. -/
theorem erratum_fl_filter_log_sign_and_order :
    let E : Matrix (Fin 2) (Fin 2) ℂ := 1
    let A : Matrix (Fin 2) (Fin 2) ℂ := -1
    let B : Matrix (Fin 2) (Fin 2) ℂ := 1
    let Ahat : Matrix (Fin 2) (Fin 2) ℂ := (-2 : ℂ) • 1
    let Bhat : Matrix (Fin 2) (Fin 2) ℂ := 1
    let Bω := freqLimitedFilterLeft E A 0 1
    let Bhatω := freqLimitedFilterLeft 1 Ahat 0 1
    let Bω_printed : Matrix (Fin 2) (Fin 2) ℂ :=
      (Complex.I / (2 * Real.pi)) •
        (Complex.log (((-1 : ℂ) + Complex.I * 1) * ((-1 : ℂ) + Complex.I * 0)⁻¹) • 1)
    let Bhatω_printed : Matrix (Fin 2) (Fin 2) ℂ :=
      (Complex.I / (2 * Real.pi)) •
        (Complex.log (((-2 : ℂ) + Complex.I * 0)⁻¹ * ((-2 : ℂ) + Complex.I * 1)) • 1)
    let Mω : Matrix (Fin 2) (Fin 2) ℂ := (1 / 3 : ℂ) • (Bω + Bhatωᴴ)
    IsHurwitzPencil E A ∧
      Bω = (-(Complex.I / (2 * Real.pi))) • (Complex.log (1 + Complex.I) • 1) ∧
      Bω ≠ Bω_printed ∧
      A * Mω + E * Mω * Ahatᴴ + Bω * (B * Bhatᴴ) + (B * Bhatᴴ) * Bhatωᴴ = 0 ∧
      A * Mω + E * Mω * Ahatᴴ + Bω_printed * (B * Bhatᴴ) + (B * Bhatᴴ) * Bhatω_printedᴴ ≠ 0 := by
  intro E A B Ahat Bhat Bω Bhatω Bω_printed Bhatω_printed Mω
  have hHurwE : IsHurwitzPencil E A := ⟨isUnit_one, fun s hs ↦ by
    have hEq : s • E - A = diagonal fun _ : Fin 2 ↦ s + 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E, A]
    rw [hEq, isUnit_diagonal, Pi.isUnit_iff]
    intro _; refine Ne.isUnit fun h0 ↦ ?_
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hre
    linarith⟩
  have hbio1 : IsBiorthogonalPencil E A 1 1 (fun _ : Fin 2 ↦ (-1 : ℂ)) := by
    refine ⟨by simp [E], ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hbio2 : IsBiorthogonalPencil (1 : Matrix (Fin 2) (Fin 2) ℂ) Ahat 1 1
      (fun _ : Fin 2 ↦ (-2 : ℂ)) := by
    refine ⟨by simp, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ahat]
  have hΛ1 : ∀ _ : Fin 2, ((-1 : ℂ)).re < 0 := fun _ ↦ by norm_num
  have hΛ2 : ∀ _ : Fin 2, ((-2 : ℂ)).re < 0 := fun _ ↦ by norm_num
  have hBω : Bω = (-(Complex.I / (2 * Real.pi))) • (Complex.log (1 + Complex.I) • 1) := by
    rw [show Bω = freqLimitedFilterLeft E A 0 1 from rfl,
      freqLimitedFilterLeft_eq_log_of_biorthogonal hbio1 hΛ1 0 1]
    have harg : Complex.I * ((1 : ℝ) : ℂ) - (-1 : ℂ) = 1 + Complex.I := by push_cast; ring
    have harg0 : Complex.I * ((0 : ℝ) : ℂ) - (-1 : ℂ) = 1 := by push_cast; ring
    have hdiag : diagonal (fun _ : Fin 2 ↦
        Complex.log (Complex.I * ((1 : ℝ) : ℂ) - (-1 : ℂ)) -
          Complex.log (Complex.I * ((0 : ℝ) : ℂ) - (-1 : ℂ))) =
        Complex.log (1 + Complex.I) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [harg, harg0, Complex.log_one]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [conjTranspose_one, inv_one, Matrix.one_mul, Matrix.mul_one, hdiag]
  have hBhatω : Bhatω = (-(Complex.I / (2 * Real.pi))) •
      ((Complex.log (2 + Complex.I) - Complex.log 2) • 1) := by
    rw [show Bhatω = freqLimitedFilterLeft 1 Ahat 0 1 from rfl,
      freqLimitedFilterLeft_eq_log_of_biorthogonal hbio2 hΛ2 0 1]
    have harg : Complex.I * ((1 : ℝ) : ℂ) - (-2 : ℂ) = 2 + Complex.I := by push_cast; ring
    have harg0 : Complex.I * ((0 : ℝ) : ℂ) - (-2 : ℂ) = 2 := by push_cast; ring
    have hdiag : diagonal (fun _ : Fin 2 ↦
        Complex.log (Complex.I * ((1 : ℝ) : ℂ) - (-2 : ℂ)) -
          Complex.log (Complex.I * ((0 : ℝ) : ℂ) - (-2 : ℂ))) =
        (Complex.log (2 + Complex.I) - Complex.log 2) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [harg, harg0]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [conjTranspose_one, inv_one, Matrix.one_mul, Matrix.mul_one, hdiag]
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hnorm1_sq : ‖(1 : ℂ) + Complex.I‖ ^ 2 = 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
  have hnorm1_gt : 1 < ‖(1 : ℂ) + Complex.I‖ := by
    nlinarith [norm_nonneg ((1 : ℂ) + Complex.I)]
  have hlog1_pos : 0 < Real.log ‖(1 : ℂ) + Complex.I‖ := Real.log_pos hnorm1_gt
  have hBω_ne : Bω ≠ Bω_printed := by
    intro heq
    have h00 := congrArg Complex.im (congrFun (congrFun heq 0) 0)
    have hp_arg : ((-1 : ℂ) + Complex.I * 1) * ((-1 : ℂ) + Complex.I * 0)⁻¹ =
        star ((1 : ℂ) + Complex.I) := by rw [Complex.ext_iff]; norm_num
    change (Bω 0 0).im =
      (((Complex.I / (2 * (Real.pi : ℂ))) •
        (Complex.log (((-1 : ℂ) + Complex.I * 1) * ((-1 : ℂ) + Complex.I * 0)⁻¹) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ))) 0 0).im at h00
    rw [hBω, hp_arg] at h00
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, neg_mul,
      Complex.neg_im, Complex.mul_im, cdiv_two_pi_re, cdiv_two_pi_im, zero_mul, zero_add,
      Complex.log_re, norm_star] at h00
    have hdiv : 0 < 1 / (2 * Real.pi) * Real.log ‖(1 : ℂ) + Complex.I‖ := by positivity
    linarith
  have hMω_sol : A * Mω + E * Mω * Ahatᴴ + Bω * (B * Bhatᴴ) + (B * Bhatᴴ) * Bhatωᴴ = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, E, B, Ahat, Bhat, Mω, conjTranspose_smul, Matrix.smul_apply, smul_eq_mul] <;> ring
  have hMω_fail : A * Mω + E * Mω * Ahatᴴ +
      Bω_printed * (B * Bhatᴴ) + (B * Bhatᴴ) * Bhatω_printedᴴ ≠ 0 := by
    intro h0
    have hdiff : (Bω_printed + Bhatω_printedᴴ) - (Bω + Bhatωᴴ) = 0 := by
      have h1 : A * Mω + E * Mω * Ahatᴴ + (Bω + Bhatωᴴ) = 0 := by
        simpa [B, Bhat, add_assoc] using hMω_sol
      have h2 : A * Mω + E * Mω * Ahatᴴ + (Bω_printed + Bhatω_printedᴴ) = 0 := by
        simpa [B, Bhat, add_assoc] using h0
      exact sub_eq_zero.mpr (add_left_cancel (h2.trans h1.symm))
    have h00 : (Bω_printed 0 0).im + ((Bhatω_printedᴴ) 0 0).im -
        ((Bω 0 0).im + ((Bhatωᴴ) 0 0).im) = 0 := by
      simpa only [Matrix.sub_apply, Matrix.add_apply, Complex.sub_im, Complex.add_im,
        Matrix.zero_apply, Complex.zero_im] using
        congrArg Complex.im (congrFun (congrFun hdiff 0) 0)
    have hp1 : ((-1 : ℂ) + Complex.I * 1) * ((-1 : ℂ) + Complex.I * 0)⁻¹ =
        star ((1 : ℂ) + Complex.I) := by rw [Complex.ext_iff]; norm_num
    have hp2 : ((-2 : ℂ) + Complex.I * 0)⁻¹ * ((-2 : ℂ) + Complex.I * 1) =
        (1 : ℂ) - Complex.I / 2 := by rw [Complex.ext_iff]; norm_num
    have hnorm2_pos : (0 : ℝ) < ‖(2 : ℂ) + Complex.I‖ := norm_pos_iff.mpr (by
      intro hz; have := congrArg Complex.im hz; norm_num at this)
    have hnorm_half : ‖(1 : ℂ) - Complex.I / 2‖ = ‖(2 : ℂ) + Complex.I‖ / 2 := by
      have hrew : (1 : ℂ) - Complex.I / 2 = star ((2 : ℂ) + Complex.I) / 2 := by
        rw [Complex.ext_iff]; norm_num
      rw [hrew, norm_div, norm_star]; norm_num
    have hlog_sub : Real.log ‖(2 : ℂ) + Complex.I‖ - Real.log 2 =
        Real.log ‖(1 : ℂ) - Complex.I / 2‖ := by
      rw [hnorm_half, Real.log_div hnorm2_pos.ne' (by norm_num)]
    have him1 : (Bω_printed 0 0).im =
        1 / (2 * Real.pi) * Real.log ‖(1 : ℂ) + Complex.I‖ := by
      dsimp only [Bω_printed]; rw [hp1]
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Complex.mul_im, cdiv_two_pi_re, cdiv_two_pi_im, zero_mul, zero_add,
        Complex.log_re, norm_star]
    have him2 : ((Bhatω_printedᴴ) 0 0).im =
        -(1 / (2 * Real.pi) * Real.log ‖(1 : ℂ) - Complex.I / 2‖) := by
      change (star (Bhatω_printed 0 0)).im = _
      dsimp only [Bhatω_printed]; rw [hp2]
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Complex.star_def, Complex.conj_im, Complex.mul_im, cdiv_two_pi_re, cdiv_two_pi_im,
        zero_mul, zero_add, Complex.log_re]
    have him3 : (Bω 0 0).im = -(1 / (2 * Real.pi) * Real.log ‖(1 : ℂ) + Complex.I‖) := by
      rw [hBω]
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, neg_mul,
        Complex.neg_im, Complex.mul_im, cdiv_two_pi_re, cdiv_two_pi_im, zero_mul, zero_add,
        Complex.log_re]
    have him4 : ((Bhatωᴴ) 0 0).im =
        1 / (2 * Real.pi) * Real.log ‖(1 : ℂ) - Complex.I / 2‖ := by
      change (star (Bhatω 0 0)).im = _
      rw [hBhatω]
      simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, neg_mul,
        Complex.star_def, Complex.conj_im, Complex.neg_im, Complex.mul_im, cdiv_two_pi_re,
        cdiv_two_pi_im, zero_mul, zero_add, Complex.sub_re, Complex.log_re, neg_neg]
      have h2n : ‖(2 : ℂ)‖ = 2 := by norm_num
      rw [h2n, hlog_sub]
    rw [him1, him2, him3, him4] at h00
    have hpi_inv : (0 : ℝ) < 1 / (2 * Real.pi) := by positivity
    have hlogs_eq : Real.log ‖(1 : ℂ) + Complex.I‖ = Real.log ‖(1 : ℂ) - Complex.I / 2‖ := by
      nlinarith
    have hnorm_half_pos : (0 : ℝ) < ‖(1 : ℂ) - Complex.I / 2‖ := by
      rw [hnorm_half]; positivity
    have hnorms_eq : ‖(1 : ℂ) + Complex.I‖ = ‖(1 : ℂ) - Complex.I / 2‖ :=
      Real.log_injOn_pos (Set.mem_Ioi.mpr (by linarith))
        (Set.mem_Ioi.mpr hnorm_half_pos) hlogs_eq
    have hsq2 : ‖(1 : ℂ) - Complex.I / 2‖ ^ 2 = 5 / 4 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; norm_num
    rw [hnorms_eq, hsq2] at hnorm1_sq
    norm_num at hnorm1_sq
  exact ⟨hHurwE, hBω, hBω_ne, hMω_sol, hMω_fail⟩

/-- End-to-end joint intended-domain non-vacuity witness: a concrete non-identity Hurwitz-stable
index-1 realization ($n_1 = 2$, $n_2 = 1$, $E_1 = \mathrm{diag}(2, 1)$,
$J_1 = \mathrm{diag}(-1, -2)$, $J_2 = \binom{1}{0}$, $J_3 = [1, 0]$, $J_4 = (1)$,
$B_1 = \binom{2}{0}$, $B_2 = 0$, $C_1 = [1, 0]$, $C_2 = 0$, $D_a = 0$) and reduced-order
realization of order $r = 1$ ($\hat A = (-1)$, $\hat B = (1)$, $\hat C = (1)$, $\hat D = 0$)
simultaneously witnessing Hurwitz pencil stability, index-1 transfer-function equivalence,
sparse structured reduced-realization equivalence, sparse saddle-point Sylvester solving,
frequency-limited Lyapunov solvability, and Wilson first-order stationarity. -/
theorem joint_index1_flmor_witness :
    let sys : Index1Realization (Fin 2) (Fin 1) (Fin 1) (Fin 1) ℝ :=
      { E₁ := diagonal ![2, 1], J₁ := diagonal ![-1, -2],
        J₂ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0,
        J₃ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0, J₄ := 1,
        B₁ := Matrix.of fun i _ ↦ if i = 0 then 2 else 0, B₂ := 0,
        C₁ := Matrix.of fun _ j ↦ if j = 0 then 1 else 0, C₂ := 0, Dₐ := 0 }
    let g := sys.toGenRealization; let gc := g.toComplex
    let W₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
    let V₀ : Matrix (Fin 2) (Fin 1) ℝ := W₀
    let Ahat : Matrix (Fin 1) (Fin 1) ℝ := -1; let Bhat : Matrix (Fin 1) (Fin 1) ℝ := 1
    let Chat : Matrix (Fin 1) (Fin 1) ℝ := 1
    let M : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 / 2 else 0
    let N : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then -1 / 4 else 0
    let Phat : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let Qhat : Matrix (Fin 1) (Fin 1) ℝ := (1 / 2 : ℝ) • 1
    let Pω := freqLimitedCtrlGramian gc.E gc.A gc.B 0 1
    let Bω := freqLimitedFilterLeft gc.E gc.A 0 1
    IsUnit sys.J₄ ∧ IsHurwitzPencil gc.E gc.A ∧ IsUnit ((1 : ℝ) • g.E - g.A) ∧
      sys.toFullRealization.transfer 1 = g.transfer 1 ∧
      sys.reducedRealization W₀ V₀ = DescriptorRealization.std Ahat Bhat Chat 0 ∧
      index1SylvesterTriSolve sys.E₁ sys.J₁ sys.J₂ sys.J₃ sys.J₄ Ahatᵀ (g.B * Bhatᵀ) = M ∧
      gc.A * Pω * gc.Eᴴ + gc.E * Pω * gc.Aᴴ +
        Bω * (gc.B * gc.Bᴴ) + (gc.B * gc.Bᴴ) * Bωᴴ = 0 ∧
      IsWilsonStationary g Bhat Chat Phat Qhat M N := by
  intro sys g gc W₀ V₀ Ahat Bhat Chat M N Phat Qhat Pω Bω
  have hJ₄ : IsUnit sys.J₄ := isUnit_one
  have hgA : g.A = diagonal ![-2, -2] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g, sys, Matrix.mul_apply]; norm_num
  have hS1 : IsUnit ((1 : ℝ) • g.E - g.A) := by
    rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_fin_two, hgA]; norm_num [g, sys]
  have hHurw : IsHurwitzPencil gc.E gc.A := by
    refine ⟨?_, fun s hs ↦ ?_⟩
    · rw [isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_fin_two]; norm_num [gc, g, sys]
    · have hgcA : gc.A = diagonal ![-2, -2] := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [gc, hgA]
      have hEq : s • gc.E - gc.A = diagonal ![2 * s + 2, s + 2] := by
        rw [hgcA]; ext i j; fin_cases i <;> fin_cases j <;> simp [gc, g, sys]; ring
      rw [hEq, isUnit_diagonal, Pi.isUnit_iff]; intro k; fin_cases k
      · refine Ne.isUnit fun h0 ↦ ?_; have hre := congrArg Complex.re h0
        simp only [Fin.zero_eta, Matrix.cons_val_zero, Complex.add_re, Complex.mul_re,
          Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero, Complex.zero_re] at hre; linarith
      · refine Ne.isUnit fun h0 ↦ ?_; have hre := congrArg Complex.re h0
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Complex.add_re,
          Complex.re_ofNat, Complex.zero_re] at hre; linarith
  have himag : ∀ ν ∈ Set.uIcc (0 : ℝ) 1, IsUnit ((Complex.I * (ν : ℂ)) • gc.E - gc.A) :=
    fun ν _ ↦ hHurw.2 (Complex.I * (ν : ℂ)) (by simp)
  have hEinv : sys.E₁⁻¹ = diagonal ![1 / 2, 1] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [sys, Matrix.mul_apply, Fin.sum_univ_two]
  have hshift : ∀ j : Fin 1,
      IsUnit ((sys.J₁ - sys.J₂ * sys.J₄⁻¹ * sys.J₃) + Ahatᵀ j j • sys.E₁) := fun j ↦ by
    fin_cases j
    rw [show sys.J₁ - sys.J₂ * sys.J₄⁻¹ * sys.J₃ = g.A from rfl, hgA,
      isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_fin_two]; norm_num [sys, Ahat]
  have hAhat_tri : Ahatᵀ.IsUpperTriangular := fun i j hij ↦ by
    change j < i at hij; fin_cases i; fin_cases j; exact absurd hij (lt_irrefl _)
  have hM_sol : g.A * M + g.E * M * Ahatᵀ + g.B * Bhatᵀ = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [g, sys, M, Ahat, Bhat, Matrix.mul_apply]
    norm_num
  refine ⟨hJ₄, hHurw, hS1, Index1Realization.transfer_eq_toGenRealization sys hJ₄ 1 hS1,
    ?_, ?_, freqLimitedCtrlGramian_lyap gc.B himag, ?_⟩
  · rw [Index1Realization.reducedRealization_eq_projected]; congr 1
    · ext i j; fin_cases i; fin_cases j
      simp [hEinv, sys, W₀, V₀, Ahat, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
    · ext i j; fin_cases i; fin_cases j; simp [hEinv, sys, W₀, Bhat, Matrix.mul_apply]
    · ext i j; fin_cases i; fin_cases j; simp [sys, W₀, V₀, Chat, Matrix.mul_apply]
    · ext i j; fin_cases i; fin_cases j; simp [sys]
  · rw [index1SylvesterTriSolve_eq_dense sys.E₁ sys.J₁ sys.J₂ sys.J₃ hJ₄ Ahatᵀ hshift]
    exact (eq_semiGenSylvesterTriSolve_of_eq_zero g.A g.E hAhat_tri hshift hM_sol).symm
  · rw [isWilsonStationary_iff]; refine ⟨?_, ?_, ?_⟩
    · ext i j; fin_cases i; fin_cases j; simp [g, sys, Phat, Qhat, M, N, Matrix.mul_apply]; norm_num
    · ext i j; fin_cases i; fin_cases j; simp [g, sys, Bhat, Qhat, N, Matrix.mul_apply]; norm_num
    · ext i j; fin_cases i; fin_cases j; simp [g, sys, Chat, Phat, M, Matrix.mul_apply]

section Erratum8Counterexample

open MeasureTheory
open scoped Matrix.Norms.L2Operator

private lemma filterLeft_one_neg_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι → ℝ) (ha : ∀ k, 0 < a k) :
    freqLimitedFilterLeft 1 (diagonal fun k ↦ (-(a k : ℂ))) (-1) 1 =
      diagonal fun k ↦ ((Real.arctan (a k)⁻¹ / Real.pi : ℝ) : ℂ) := by
  set M : Matrix ι ι ℂ := diagonal fun k ↦ (-(a k : ℂ))
  have hinv_diag : ∀ ν : ℝ, ((Complex.I * (ν : ℂ)) • (1 : Matrix ι ι ℂ) - M)⁻¹ =
      diagonal fun k ↦ (Complex.I * (ν : ℂ) - (-(a k : ℂ)))⁻¹ := fun ν ↦ by
    have hpen : (Complex.I * (ν : ℂ)) • (1 : Matrix ι ι ℂ) - M =
        diagonal fun k ↦ Complex.I * (ν : ℂ) - (-(a k : ℂ)) := by
      ext i j; by_cases hij : i = j <;> simp [M, hij]
    rw [hpen]; refine Matrix.inv_eq_right_inv ?_
    rw [diagonal_mul_diagonal]; convert diagonal_one (n := ι) (α := ℂ) using 2
    ext k; refine mul_inv_cancel₀ fun h0 ↦ ?_
    have hr := congrArg Complex.re h0; simp at hr; linarith [ha k]
  have hcont : Continuous fun ν : ℝ ↦
      diagonal fun k : ι ↦ (Complex.I * (ν : ℂ) - (-(a k : ℂ)))⁻¹ := by
    refine continuous_matrix fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      have hc : Continuous fun ν : ℝ ↦ (Complex.I * (ν : ℂ) - (-(a i : ℂ)))⁻¹ :=
        ((continuous_const.mul Complex.continuous_ofReal).sub continuous_const).inv₀
          fun ν h0 ↦ by have hr := congrArg Complex.re h0; simp at hr; linarith [ha i]
      simpa using hc
    · simpa [hij] using (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℂ))
  ext i j
  let projIJ : Matrix ι ι ℂ →L[ℝ] ℂ :=
    { toFun := fun X ↦ X i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      cont := (continuous_apply j).comp (continuous_apply i) }
  have hproj := projIJ.intervalIntegral_comp_comm (hcont.intervalIntegrable (μ := volume) (-1) 1)
  rw [freqLimitedFilterLeft_def, Matrix.smul_apply, smul_eq_mul]
  simp only [Matrix.one_mul, hinv_diag]
  change ((2 * Real.pi : ℂ)⁻¹) *
      projIJ (∫ ν in (-1 : ℝ)..1, diagonal fun k : ι ↦ (Complex.I * (ν : ℂ) - (-(a k : ℂ)))⁻¹) = _
  rw [← hproj]
  by_cases hij : i = j
  · subst hij
    have hfun : (fun ν : ℝ ↦
        projIJ (diagonal fun k : ι ↦ (Complex.I * (ν : ℂ) - (-(a k : ℂ)))⁻¹)) =
        fun ν : ℝ ↦ (Complex.I * (ν : ℂ) - (-(a i : ℂ)))⁻¹ := by
      ext ν; change (diagonal fun k : ι ↦ (Complex.I * (ν : ℂ) - (-(a k : ℂ)))⁻¹) i i = _; simp
    have hμ : (-(a i : ℂ)).re < 0 := by simp [ha i]
    have hint := integral_inv_imag_sub_eq_arctan_sub_log hμ (-1) 1
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [hfun, hint]
    simp only [Complex.neg_re, Complex.ofReal_re, neg_neg, Complex.neg_im, Complex.ofReal_im,
      neg_zero, sub_zero, one_div, neg_div, Real.arctan_neg, sub_neg_eq_add]
    have hsq : (-1 : ℝ) ^ 2 + a i ^ 2 = (1 : ℝ) ^ 2 + a i ^ 2 := by ring
    rw [hsq, sub_self, Complex.ofReal_zero, mul_zero, sub_zero, diagonal_apply_eq]
    push_cast; field_simp [hpi]; ring
  · have hfun : (fun ν : ℝ ↦
        projIJ (diagonal fun k : ι ↦ (Complex.I * (ν : ℂ) - (-(a k : ℂ)))⁻¹)) = 0 := by
      ext ν; change (diagonal fun k : ι ↦ (Complex.I * (ν : ℂ) - (-(a k : ℂ)))⁻¹) i j = 0
      simp [hij]
    rw [hfun, Pi.zero_def, intervalIntegral.integral_const, smul_zero, mul_zero,
      diagonal_apply_ne _ hij]

/-- **Counterexample to unconditional Wilson stationarity of FL-TSIA fixed points** (`main1.tex`,
Section 3, lines 340--345 and Algorithm 2 ``): on $[-1, 1]$, the
complexifications `sys := sysℝ.toComplex` and `red := redℝ.toComplex` of a Hurwitz-stable $2 \times
2$ standard realization ($E = I_2$, $A = \mathrm{diag}(-(\sqrt{3})^{-1}, -\sqrt{3})$) and minimal
Hurwitz-stable $1 \times 1$ reduced model ($\hat E = 1, \hat A = -1, \hat B = \hat C =
\sqrt{144/35}$) satisfy `flTsiaStep sys red (-1) 1 = red` with invertible $M_\omega^\mathrm{H}
N_\omega = -1$, yet $\hat P_\omega = \frac{36}{35} I_1 \ne I_1$ and `IsHermitianWilsonStationary`
fails for every $\hat Q_\omega$. -/
theorem erratum_fl_tsia_fixedPoint_not_wilson :
    let s3 : ℝ := Real.sqrt 3; let σ : ℝ := Real.sqrt (144 / 35)
    let sysℝ : DescriptorRealization (Fin 2) (Fin 1) (Fin 1) ℝ :=
      { E := 1, A := diagonal ![-s3⁻¹, -s3],
        B := Matrix.of fun i _ ↦
          if i = 0 then 12 / (7 * σ) * (s3⁻¹ + 1) else 12 / (5 * σ) * (s3 + 1),
        C := Matrix.of fun _ j ↦ if j = 0 then 12 / (7 * σ) else 12 / (5 * σ), D := 0 }
    let redℝ : DescriptorRealization (Fin 1) (Fin 1) (Fin 1) ℝ :=
      DescriptorRealization.std (-1) (σ • 1) (σ • 1) 0
    let sys := sysℝ.toComplex; let red := redℝ.toComplex
    let Phatω := freqLimitedCtrlGramian 1 red.A red.B (-1) 1
    sys.E = 1 ∧ (sysℝ.E⁻¹ * sysℝ.A).IsHurwitzStable ∧ (redℝ.E⁻¹ * redℝ.A).IsHurwitzStable ∧
      IsHurwitzPencil sys.E sys.A ∧ IsHurwitzPencil red.E red.A ∧
      IsUnit ((flTsiaTrialSolve sys red (-1) 1)ᴴ * flTsiaTestSolve sys red (-1) 1) ∧
      flTsiaStep sys red (-1) 1 = red ∧
      Phatω = ((36 / 35 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) ∧ Phatω ≠ 1 ∧
      ∀ Qhatω : Matrix (Fin 1) (Fin 1) ℂ,
        ¬ IsHermitianWilsonStationary sys red.B red.C Phatω Qhatω
            (flTsiaTrialSolve sys red (-1) 1) (flTsiaTestSolve sys red (-1) 1) := by
  intro s3 σ sysℝ redℝ sys red Phatω
  have hs3_pos : 0 < s3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : s3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by norm_num)
  have hσ_sq : σ ^ 2 = 144 / 35 := Real.sq_sqrt (by norm_num)
  have hH_sys : (sysℝ.E⁻¹ * sysℝ.A).IsHurwitzStable := by
    have hEA : sysℝ.E⁻¹ * sysℝ.A = diagonal ![-s3⁻¹, -s3] := by simp [sysℝ]
    rw [hEA, Matrix.isHurwitzStable_diagonal_iff]; intro i; fin_cases i <;> simp [hs3_pos]
  have hH_red : (redℝ.E⁻¹ * redℝ.A).IsHurwitzStable := by
    have hEA : redℝ.E⁻¹ * redℝ.A = diagonal ![-1] := by
      ext i j; fin_cases i; fin_cases j; simp [redℝ]
    rw [hEA, Matrix.isHurwitzStable_diagonal_iff]; intro i; fin_cases i; norm_num
  have hP_sys : IsHurwitzPencil sys.E sys.A :=
    isHurwitzPencil_toComplex sysℝ (by simp [sysℝ]) hH_sys
  have hP_red : IsHurwitzPencil red.E red.A :=
    isHurwitzPencil_toComplex redℝ (by simp [redℝ]) hH_red
  let a₂ : Fin 2 → ℝ := ![s3⁻¹, s3]
  have ha₂_pos : ∀ k, 0 < a₂ k := fun k ↦ by fin_cases k <;> simp [a₂, hs3_pos]
  have hsysA : sys.A = diagonal fun k ↦ (-(a₂ k : ℂ)) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sys, sysℝ, a₂]
  have hredA : red.A = diagonal fun _ : Fin 1 ↦ (-(1 : ℝ) : ℂ) := by
    ext i j; fin_cases i; fin_cases j; simp [red, redℝ]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hE1 : sys.E = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [sys, sysℝ]
  have hBω : freqLimitedFilterLeft sys.E sys.A (-1) 1 = diagonal ![1 / 3, 1 / 6] := by
    rw [hE1, hsysA, filterLeft_one_neg_diagonal a₂ ha₂_pos]
    ext i j; fin_cases i <;> fin_cases j
    · simp only [a₂, Complex.ofReal_div, Fin.zero_eta, Fin.isValue, diagonal_apply_eq,
        Nat.succ_eq_add_one, Nat.reduceAdd, inv_inv, one_div, cons_val_zero]
      rw [Real.arctan_sqrt_three]; push_cast; field_simp [hpi_ne]
    · simp [a₂]
    · simp [a₂]
    · simp only [a₂, Complex.ofReal_div, Fin.mk_one, Fin.isValue, diagonal_apply_eq,
        Nat.succ_eq_add_one, Nat.reduceAdd, cons_val_one, cons_val_fin_one]
      rw [Real.arctan_inv_sqrt_three, one_div]; push_cast; field_simp [hpi_ne]
  have hCω : freqLimitedFilterRight sys.E sys.A (-1) 1 = diagonal ![1 / 3, 1 / 6] := by
    have hRL : freqLimitedFilterRight 1 sys.A (-1) 1 = freqLimitedFilterLeft 1 sys.A (-1) 1 := by
      simp [freqLimitedFilterRight_def, freqLimitedFilterLeft_def]
    rw [hE1, hRL, ← hE1, hBω]
  have hBhatω : freqLimitedFilterLeft 1 red.A (-1) 1 = (1 / 4 : ℂ) • 1 := by
    rw [hredA, filterLeft_one_neg_diagonal (fun _ : Fin 1 ↦ (1 : ℝ)) (fun _ ↦ one_pos)]
    ext i j; fin_cases i; fin_cases j; simp [Real.arctan_one]; field_simp [hpi_ne]
  have hChatω : freqLimitedFilterRight 1 red.A (-1) 1 = (1 / 4 : ℂ) • 1 := by
    have hRL : freqLimitedFilterRight 1 red.A (-1) 1 = freqLimitedFilterLeft 1 red.A (-1) 1 := by
      simp [freqLimitedFilterRight_def, freqLimitedFilterLeft_def]
    rw [hRL, hBhatω]
  have hAsym : sys.Aᴴ = sys.A := by ext i j; fin_cases i <;> fin_cases j <;> simp [sys, sysℝ]
  have hredAsym : red.Aᴴ = red.A := by ext i j; fin_cases i; fin_cases j; simp [red, redℝ]
  have hL : IsUnit (semiGenSylvesterMap sys.A 1 red.A) := by
    refine isUnit_semiGenSylvesterMap_of_existsUnique fun F ↦ ?_
    let d : Fin 2 → ℂ := fun i ↦ -((a₂ i : ℂ) + 1)
    have hd_ne : ∀ i, d i ≠ 0 := fun i h0 ↦ by
      have hr := congrArg Complex.re h0; simp [d] at hr; linarith [ha₂_pos i]
    refine ⟨Matrix.of fun i j ↦ -F i j / d i, ?_, fun X hX ↦ ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        (simp only [hsysA, hredA, Matrix.mul_apply, Matrix.add_apply, Matrix.zero_apply,
          Matrix.of_apply, diagonal_apply, Matrix.one_apply, Fin.sum_univ_two, Fin.sum_univ_one]
         field_simp [hd_ne 0, hd_ne 1]; simp [d]; ring)
    · ext i j; have hij := congrFun (congrFun hX i) j
      have hlin : d i * X i j + F i j = 0 := by
        fin_cases i <;> fin_cases j <;>
          (simp [hsysA, hredA, Matrix.mul_apply, d] at hij ⊢; linear_combination hij)
      have hmul : d i * X i j = -F i j := eq_neg_of_add_eq_zero_left hlin
      simp only [Matrix.of_apply]; field_simp [hd_ne i]; linear_combination hmul
  have hLc : IsUnit (semiGenSylvesterMap sys.A sys.E red.Aᴴ) := by rwa [hE1, hredAsym]
  have hLo : IsUnit (semiGenSylvesterMap sys.Aᴴ sys.Eᴴ red.A) := by
    rwa [hE1, conjTranspose_one, hAsym]
  let M₀ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ 1
  let N₀ : Matrix (Fin 2) (Fin 1) ℂ :=
    Matrix.of fun i _ ↦ if i = 0 then (((s3 - 3) / 2 : ℝ) : ℂ) else (((1 - s3) / 2 : ℝ) : ℂ)
  have hs3_c : (s3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs3_pos.ne'
  have hσ_c : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hσ_pos.ne'
  have hs3_sq_c : (s3 : ℂ) ^ 2 = 3 := by rw [← Complex.ofReal_pow, hs3_sq]; push_cast; rfl
  have hσ_sq_c : (σ : ℂ) ^ 2 = 144 / 35 := by rw [← Complex.ofReal_pow, hσ_sq]; push_cast; rfl
  have hM_eq : flTsiaTrialSolve sys red (-1) 1 = M₀ := by
    refine ((flTsiaTrialSolve_sylvester hLc).2 M₀ ?_).symm
    rw [hBω, hBhatω]; ext i j; fin_cases i <;> fin_cases j <;>
      (simp [sys, sysℝ, red, redℝ, M₀, Matrix.mul_apply]; field_simp [hs3_c, hσ_c]; ring)
  have hN_eq : flTsiaTestSolve sys red (-1) 1 = N₀ := by
    refine ((flTsiaTestSolve_sylvester hLo).2 N₀ ?_).symm
    rw [hCω, hChatω]; ext i j; fin_cases i <;> fin_cases j
    · simp [sys, sysℝ, red, redℝ, N₀, Matrix.mul_apply]; field_simp [hs3_c, hσ_c]
      ring_nf; rw [hs3_sq_c]; ring
    · simp [sys, sysℝ, red, redℝ, N₀, Matrix.mul_apply]; field_simp [hσ_c]
      ring_nf; rw [hs3_sq_c]; ring
  have hMN_prod : M₀ᴴ * N₀ = -1 := by
    ext i j; fin_cases i; fin_cases j; simp [M₀, N₀, Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hVW : IsUnit ((flTsiaTrialSolve sys red (-1) 1)ᴴ * flTsiaTestSolve sys red (-1) 1) := by
    rw [hM_eq, hN_eq, hMN_prod]; exact ⟨⟨-1, -1, by norm_num, by norm_num⟩, rfl⟩
  have hW_norm : tsiaNormalizeWHerm N₀ M₀ = -N₀ := by
    have hinv_neg1 : ((-1 : Matrix (Fin 1) (Fin 1) ℂ))⁻¹ = -1 :=
      Matrix.inv_eq_right_inv (by norm_num)
    rw [tsiaNormalizeWHerm_def, hMN_prod, hinv_neg1, Matrix.mul_neg, Matrix.mul_one]
  have hfp : flTsiaStep sys red (-1) 1 = red := by
    have hEinv : sys.E⁻¹ = 1 := by rw [hE1, inv_one]
    rw [flTsiaStep_def, hM_eq, hN_eq]; dsimp only; rw [hW_norm, hEinv]
    have hD0 : sys.D = red.D := by ext i j; fin_cases i; fin_cases j; simp [sys, sysℝ, red, redℝ]
    have hred_std : red = DescriptorRealization.std red.A red.B red.C red.D := by
      ext i j <;> fin_cases i <;> fin_cases j <;> simp [red, redℝ]
    rw [hred_std, hD0]; congr 1
    · ext i j; fin_cases i; fin_cases j
      simp [sys, sysℝ, red, redℝ, M₀, N₀, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]
      field_simp [hs3_c]; ring_nf
      rw [show (s3 : ℂ) ^ 3 = (s3 : ℂ) ^ 2 * s3 by ring, hs3_sq_c]; ring
    · ext i j; fin_cases i; fin_cases j
      simp [sys, sysℝ, red, redℝ, N₀, Matrix.mul_apply, Fin.sum_univ_two, map_ofNat]
      field_simp [hs3_c, hσ_c]; ring_nf
      rw [show (s3 : ℂ) ^ 3 = (s3 : ℂ) ^ 2 * s3 by ring, hs3_sq_c, hσ_sq_c]; ring
    · ext i j; fin_cases i; fin_cases j
      simp [sys, sysℝ, red, redℝ, M₀, Matrix.mul_apply, Fin.sum_univ_two]
      field_simp [hσ_c]; rw [hσ_sq_c]; ring
  have hPhat_val : Phatω = ((36 / 35 : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    have hredE1 : red.E = 1 := by ext i j; fin_cases i; fin_cases j; simp [red, redℝ]
    have hP_red1 : IsHurwitzPencil 1 red.A := hredE1 ▸ hP_red
    obtain ⟨_, _, huniq⟩ := existsUnique_freqLimitedCtrlLyap hP_red1 red.B (-1) 1
    have hP_lyap := freqLimitedCtrlGramian_lyap (E := 1) (A := red.A) red.B
      (ω₁ := -1) (ω₂ := 1) fun ν _ ↦ hP_red1.2 (Complex.I * (ν : ℂ)) (by simp)
    have hcand : red.A * ((36 / 35 : ℂ) • 1) * (1 : Matrix (Fin 1) (Fin 1) ℂ)ᴴ +
        1 * ((36 / 35 : ℂ) • 1) * red.Aᴴ +
        freqLimitedFilterLeft 1 red.A (-1) 1 * (red.B * red.Bᴴ) +
        (red.B * red.Bᴴ) * (freqLimitedFilterLeft 1 red.A (-1) 1)ᴴ = 0 := by
      rw [hBhatω]; ext i j; fin_cases i; fin_cases j
      simp [red, redℝ, Matrix.mul_apply]; linear_combination (1 / 2 : ℂ) * hσ_sq_c
    exact (huniq Phatω hP_lyap).trans (huniq _ hcand).symm
  have hPhat_ne : Phatω ≠ 1 := by
    rw [hPhat_val]; intro heq; have h00 := congrFun (congrFun heq 0) 0; norm_num at h00
  refine ⟨hE1, hH_sys, hH_red, hP_sys, hP_red, hVW, hfp, hPhat_val, hPhat_ne, fun Qhatω hW ↦ ?_⟩
  have hW3 := (isHermitianWilsonStationary_iff _ _ _ _ _ _ _).mp hW |>.2.2
  rw [hM_eq] at hW3
  have hval : (red.C * Phatω - sys.C * M₀) 0 0 = (1 / 35 : ℂ) * (σ : ℂ) := by
    rw [hPhat_val]; simp [sys, sysℝ, red, redℝ, M₀, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp [hσ_c]; rw [hσ_sq_c]; ring
  have h00 := congrFun (congrFun hW3 0) 0
  rw [hval, Matrix.zero_apply] at h00
  exact mul_ne_zero (by norm_num) hσ_c h00

end Erratum8Counterexample

end Papers.arxiv_2101_04566
