module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Cenk Demir, Shumon Koga, and Miroslav Krstic, "Neuron Growth Control by PDE Backstepping: Axon
Length Regulation by Tubulin Flux Actuation in Soma", arXiv:2109.14095 (v1, 2021-09-28),
https://arxiv.org/abs/2109.14095. Original paper copyright (c) 2021 the authors, licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.Matrix.HurwitzLyapunov
public import PaperLib.Analysis.Matrix.RayleighBound
public import PaperLib.Analysis.ODE.RouthHurwitz
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Data.Matrix.Block
public import Papers.arxiv_2109_14095.Model

import PaperLib.Optimization.Control.Controllability.Gramian
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.LinearAlgebra.Matrix.DotProduct

/-!
# Backstepping Gain Kernels, Hurwitz Criterion, and Lyapunov Matrix

Formalization of Section 3.1 (feedback gain Hurwitz condition and Lyapunov matrix) and
Section 3.2 (forward and inverse gain kernel equations and uniform compact bounds) of Cenk Demir,
Shumon Koga, and Miroslav Krstic, *Neuron Growth Control by PDE Backstepping: Axon Length Regulation
by Tubulin Flux Actuation in Soma* (`arXiv:2109.14095v1`,
`final_CDC_draft.tex`).

## Main declarations

- **Closed-loop Hurwitz criterion and Lyapunov solution**: `closedLoopMatA`,
  `isHurwitzStable_closedLoopMatA_iff`, `isHurwitzStable_closedLoopMatA`, `lyapunovMatrixP`,
  `lyapunovMatrixP_posDef`, `lyapunovMatrixP_eq`, `lambdaMin`, `lambdaMax`, `lambdaMin_pos`,
  `lambdaMin_le_lambdaMax`, `lambdaMax_pos`, `lambdaMin_mul_dotProduct_le`,
  `dotProduct_le_lambdaMax_mul_dotProduct`, `exists_posDef_lyapunov_solution`.
- **Forward gain kernels (`\eqref{kernel1}`--`\eqref{kernel3}`, `\eqref{phiup1}`--`\eqref{phix}`)**:
  `matN1`, `matN1Paper`, `phiKernel`, `phiKernelDeriv`, `phiKernelSecondDeriv`,
  `backsteppingKernel`, `hasDerivAt_phiKernel`, `hasDerivAt_phiKernelDeriv`, `phiKernel_ode`,
  `backsteppingKernel_pde`, `backsteppingKernel_diag`, `backsteppingKernel_right`.
- **Inverse gain kernels (`\eqref{eqn:inv-ker-1}`--`\eqref{eqn:inv-ker-6}`)**:
  `matN2`, `invPhiKernel`, `invPhiKernelDeriv`, `invPhiKernelSecondDeriv`, `invBacksteppingKernel`,
  `hasDerivAt_invPhiKernel`, `hasDerivAt_invPhiKernelDeriv`, `invPhiKernel_ode`,
  `invBacksteppingKernel_pde`, `invBacksteppingKernel_diag`, `invBacksteppingKernel_right`.
- **Uniform kernel & forcing bounds**: `targetForcingVec`, `targetForcingVecDeriv`,
  `exists_kernel_bounds`, `exists_targetForcing_bounds`.

## Source correspondence

- Section 3.1 (``, lines 353--359): `closedLoopMatA`,
  `isHurwitzStable_closedLoopMatA_iff`, `isHurwitzStable_closedLoopMatA`.
- Section 3.2 (``--``, ``--``,
  lines 408--457): `matN1`, `phiKernel`, `backsteppingKernel`, `matN2`, `invPhiKernel`,
  `invBacksteppingKernel`.
- Section 4.3 (``, lines 579--587, 680): `lyapunovMatrixP`, `lambdaMin`,
  `lambdaMax`, `exists_posDef_lyapunov_solution`, `exists_targetForcing_bounds`.

## Formalization Notes

See `README.md#formalization-notes` for sign discrepancies in `\eqref{phiODE1}`,
`\eqref{phiup1}`, `\eqref{phix}` (`matN1Paper` vs `matN1`), `\eqref{phiODE3}`, and
`\eqref{eqn:inv-ker-2}`--`\eqref{eqn:inv-ker-5}`. `Kernels.lean` formalizes the corrected ODEs
and matrices `matN1` and `matN2` giving exact PDE matching and Volterra invertibility, while also
exposing `matN1Paper` for explicit comparison.
-/

@[expose] public section

namespace Papers.arxiv_2109_14095

open MeasureTheory Set
open scoped Matrix

/-! ### 1. Closed-Loop Matrix `A + B Kᵀ`, Hurwitz Criterion, and Lyapunov Solution -/

section HurwitzAndLyapunov

/-- Closed-loop state matrix $A + B K^\top$ from `` and ``. -/
noncomputable def closedLoopMatA (p : AxonParameters) (K : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  p.matA + Matrix.vecMulVec p.vecB K

/-- Definitional unfolding of `closedLoopMatA`. -/
theorem closedLoopMatA_def (p : AxonParameters) (K : Fin 2 → ℝ) :
    closedLoopMatA p K = p.matA + Matrix.vecMulVec p.vecB K := rfl

@[simp] theorem closedLoopMatA_zero_zero (p : AxonParameters) (K : Fin 2 → ℝ) :
    closedLoopMatA p K 0 0 = p.tildeA - p.beta * K 0 := by
  simp [closedLoopMatA_def, Matrix.vecMulVec_apply]; ring

@[simp] theorem closedLoopMatA_zero_one (p : AxonParameters) (K : Fin 2 → ℝ) :
    closedLoopMatA p K 0 1 = -p.beta * K 1 := by
  simp [closedLoopMatA_def, Matrix.vecMulVec_apply]

@[simp] theorem closedLoopMatA_one_zero (p : AxonParameters) (K : Fin 2 → ℝ) :
    closedLoopMatA p K 1 0 = p.rG := by
  simp [closedLoopMatA_def, Matrix.vecMulVec_apply]

@[simp] theorem closedLoopMatA_one_one (p : AxonParameters) (K : Fin 2 → ℝ) :
    closedLoopMatA p K 1 1 = 0 := by
  simp [closedLoopMatA_def, Matrix.vecMulVec_apply]

/-- Trace of `closedLoopMatA p K` equals `\tilde{a} - \beta k_1`. -/
theorem trace_closedLoopMatA (p : AxonParameters) (K : Fin 2 → ℝ) :
    (closedLoopMatA p K).trace = p.tildeA - p.beta * K 0 := by
  rw [Matrix.trace_fin_two]; simp

/-- Determinant of `closedLoopMatA p K` equals `r_{\mathrm{g}} \beta k_2`. -/
theorem det_closedLoopMatA (p : AxonParameters) (K : Fin 2 → ℝ) :
    (closedLoopMatA p K).det = p.rG * p.beta * K 1 := by
  rw [Matrix.det_fin_two]; simp; ring

/-- **Routh–Hurwitz equivalence for `A + B Kᵀ` (``)**: when `\beta > 0` and
`r_{\mathrm{g}} > 0`, `A + B Kᵀ` is Hurwitz stable if and only if
`k_1 > \tilde{a} / \beta` and `k_2 > 0`. -/
theorem isHurwitzStable_closedLoopMatA_iff (p : AxonParameters) (K : Fin 2 → ℝ)
    (hbeta : 0 < p.beta) (hrG : 0 < p.rG) :
    (closedLoopMatA p K).IsHurwitzStable ↔ p.tildeA / p.beta < K 0 ∧ 0 < K 1 := by
  rw [Matrix.isHurwitzStable_fin_two_iff, trace_closedLoopMatA, det_closedLoopMatA]
  constructor
  · rintro ⟨htr, hdet⟩
    refine ⟨(div_lt_iff₀ hbeta).2 (by linarith), ?_⟩
    have hpos : 0 < p.rG * p.beta := mul_pos hrG hbeta
    exact (mul_pos_iff_of_pos_left hpos).1 hdet
  · rintro ⟨hk0, hk1⟩
    have hmul := (div_lt_iff₀ hbeta).1 hk0
    exact ⟨by linarith, mul_pos (mul_pos hrG hbeta) hk1⟩

/-- Physical parameters together with `k_1 > \tilde{a}/\beta` and `k_2 > 0` ensure `A + B Kᵀ`
is Hurwitz stable. -/
theorem isHurwitzStable_closedLoopMatA {p : AxonParameters} {K : Fin 2 → ℝ}
    (hp : p.IsPhysical) (hk0 : p.tildeA / p.beta < K 0) (hk1 : 0 < K 1) :
    (closedLoopMatA p K).IsHurwitzStable :=
  (isHurwitzStable_closedLoopMatA_iff p K (p.beta_pos hp.1 hp.2.2.1) hp.2.2.2.1).2 ⟨hk0, hk1⟩

/-- Canonical continuous Lyapunov solution matrix $P := \int_0^\infty e^{t (A+BK^\top)^\top}
e^{t (A+BK^\top)}\,dt$ solving $(A+BK^\top)^\top P + P(A+BK^\top) = -I$. -/
noncomputable def lyapunovMatrixP (p : AxonParameters) (K : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.infiniteControllabilityGramian (closedLoopMatA p K)ᵀ (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Definitional unfolding of `lyapunovMatrixP`. -/
theorem lyapunovMatrixP_def (p : AxonParameters) (K : Fin 2 → ℝ) :
    lyapunovMatrixP p K =
      Matrix.infiniteControllabilityGramian (closedLoopMatA p K)ᵀ
        (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
  rfl

private theorem isControllable_one (M : Matrix (Fin 2) (Fin 2) ℝ) :
    M.IsControllable (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  rw [Matrix.isControllable_iff_isObservable_transpose, Matrix.isObservable_iff_forall_eq_zero]
  intro v hv
  simpa using hv 0

/-- When `closedLoopMatA p K` is Hurwitz stable, `lyapunovMatrixP p K` is positive definite. -/
theorem lyapunovMatrixP_posDef {p : AxonParameters} {K : Fin 2 → ℝ}
    (hH : (closedLoopMatA p K).IsHurwitzStable) : (lyapunovMatrixP p K).PosDef :=
  hH.transpose.posDef_infiniteControllabilityGramian (isControllable_one _)

/-- When `closedLoopMatA p K` is Hurwitz stable, `lyapunovMatrixP p K` solves the continuous
Lyapunov equation `(A + B Kᵀ)ᵀ P + P (A + B Kᵀ) = -1`. -/
theorem lyapunovMatrixP_eq {p : AxonParameters} {K : Fin 2 → ℝ}
    (hH : (closedLoopMatA p K).IsHurwitzStable) :
    (closedLoopMatA p K)ᵀ * lyapunovMatrixP p K +
      lyapunovMatrixP p K * closedLoopMatA p K = -1 := by
  have h := hH.transpose.mul_infiniteControllabilityGramian_add_mul_transpose
    (1 : Matrix (Fin 2) (Fin 2) ℝ)
  simpa [lyapunovMatrixP_def] using h

/-- Smallest eigenvalue $\lambda_{\min}(P)$ of a `2 × 2` real Hermitian matrix `P`. -/
noncomputable def lambdaMin {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.IsHermitian) : ℝ :=
  hP.eigenvalues₀ ⟨1, by decide⟩

/-- Largest eigenvalue $\lambda_{\max}(P)$ of a `2 × 2` real Hermitian matrix `P`. -/
noncomputable def lambdaMax {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.IsHermitian) : ℝ :=
  hP.eigenvalues₀ ⟨0, by decide⟩

/-- Definitional unfolding of `lambdaMin`. -/
theorem lambdaMin_def {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.IsHermitian) :
    lambdaMin hP = hP.eigenvalues₀ ⟨1, by decide⟩ := rfl

/-- Definitional unfolding of `lambdaMax`. -/
theorem lambdaMax_def {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.IsHermitian) :
    lambdaMax hP = hP.eigenvalues₀ ⟨0, by decide⟩ := rfl

/-- Positivity of `lambdaMin` for positive-definite `2 × 2` matrices. -/
theorem lambdaMin_pos {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) :
    0 < lambdaMin hP.isHermitian := by
  rw [lambdaMin_def, ← Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hP.isHermitian]
  exact hP.eigenvalues_pos _

/-- Ordering `lambdaMin ≤ lambdaMax` for any `2 × 2` Hermitian matrix. -/
theorem lambdaMin_le_lambdaMax {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.IsHermitian) :
    lambdaMin hP ≤ lambdaMax hP :=
  hP.eigenvalues₀_antitone (by decide : (⟨0, by decide⟩ : Fin 2) ≤ ⟨1, by decide⟩)

/-- Positivity of `lambdaMax` for positive-definite `2 × 2` matrices. -/
theorem lambdaMax_pos {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.PosDef) :
    0 < lambdaMax hP.isHermitian :=
  lt_of_lt_of_le (lambdaMin_pos hP) (lambdaMin_le_lambdaMax hP.isHermitian)

private lemma inner_toEuclideanLin_eq_dotProduct (P : Matrix (Fin 2) (Fin 2) ℝ)
    (v : Fin 2 → ℝ) :
    @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ (WithLp.toLp 2 v)
        (P.toEuclideanLin (WithLp.toLp 2 v)) = v ⬝ᵥ P *ᵥ v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rfl

private lemma norm_sq_toLp_eq_dotProduct (v : Fin 2 → ℝ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = v ⬝ᵥ v := by
  rw [EuclideanSpace.norm_sq_eq, dotProduct, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq]

/-- Lower Rayleigh bound `\lambda_{\min}(P) (v \cdot v) \le v \cdot (P v)` (``). -/
theorem lambdaMin_mul_dotProduct_le {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.IsHermitian)
    (v : Fin 2 → ℝ) :
    lambdaMin hP * (v ⬝ᵥ v) ≤ v ⬝ᵥ P *ᵥ v := by
  have h := hP.eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin (WithLp.toLp 2 v)
  rw [norm_sq_toLp_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct] at h
  exact h

/-- Upper Rayleigh bound `v \cdot (P v) \le \lambda_{\max}(P) (v \cdot v)` (``). -/
theorem dotProduct_le_lambdaMax_mul_dotProduct {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : P.IsHermitian)
    (v : Fin 2 → ℝ) :
    v ⬝ᵥ P *ᵥ v ≤ lambdaMax hP * (v ⬝ᵥ v) := by
  have h := hP.inner_toEuclideanLin_le_eigenvalues₀_zero_mul_norm_sq (WithLp.toLp 2 v)
  rw [norm_sq_toLp_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct] at h
  exact h

/-- Existence of symmetric positive-definite matrices `P` and `Q` solving the continuous Lyapunov
equation `(A + B Kᵀ)ᵀ P + P (A + B Kᵀ) = -Q` whenever `A + B Kᵀ` is Hurwitz stable. -/
theorem exists_posDef_lyapunov_solution (p : AxonParameters) (K : Fin 2 → ℝ)
    (hH : (closedLoopMatA p K).IsHurwitzStable) :
    ∃ P Q : Matrix (Fin 2) (Fin 2) ℝ, P.PosDef ∧ Q.PosDef ∧
      (closedLoopMatA p K)ᵀ * P + P * closedLoopMatA p K = -Q :=
  ⟨lyapunovMatrixP p K, 1, lyapunovMatrixP_posDef hH, Matrix.PosDef.one, lyapunovMatrixP_eq hH⟩

end HurwitzAndLyapunov

/-! ### 2. Gain-Kernel State Matrices and Forward/Inverse Kernels -/

section KernelDefinitions

/-- Corrected `4 × 4` block state matrix
$N_1^{\mathrm{corr}} = \begin{bmatrix} 0 & \frac{1}{D}(g I + A + \frac{a}{D} B C^\top) \\
I & \frac{1}{D}(a I - B C^\top) \end{bmatrix}$ on `Fin 2 ⊕ Fin 2` for the forward gain kernel
ODE matching `\eqref{tar-PDE}`--`\eqref{tar-ODE}`. -/
noncomputable def matN1 (p : AxonParameters) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks 0
    ((1 / p.D) • (p.g • (1 : Matrix (Fin 2) (Fin 2) ℝ) + p.matA +
      (p.a / p.D) • Matrix.vecMulVec p.vecB p.vecC))
    (1 : Matrix (Fin 2) (Fin 2) ℝ)
    ((1 / p.D) • (p.a • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Matrix.vecMulVec p.vecB p.vecC))

/-- Definitional unfolding of `matN1`. -/
theorem matN1_def (p : AxonParameters) :
    matN1 p = Matrix.fromBlocks 0
      ((1 / p.D) • (p.g • (1 : Matrix (Fin 2) (Fin 2) ℝ) + p.matA +
        (p.a / p.D) • Matrix.vecMulVec p.vecB p.vecC))
      (1 : Matrix (Fin 2) (Fin 2) ℝ)
      ((1 / p.D) • (p.a • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Matrix.vecMulVec p.vecB p.vecC)) :=
  rfl

/-- Literal `4 × 4` matrix printed in `\eqref{phix}` of the source preprint (having
`+\frac{1}{D}(B C^\top + a I)` in the lower-right block). -/
noncomputable def matN1Paper (p : AxonParameters) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks 0
    ((1 / p.D) • (p.g • (1 : Matrix (Fin 2) (Fin 2) ℝ) + p.matA +
      (p.a / p.D) • Matrix.vecMulVec p.vecB p.vecC))
    (1 : Matrix (Fin 2) (Fin 2) ℝ)
    ((1 / p.D) • (Matrix.vecMulVec p.vecB p.vecC + p.a • (1 : Matrix (Fin 2) (Fin 2) ℝ)))

/-- Definitional unfolding of `matN1Paper`. -/
theorem matN1Paper_def (p : AxonParameters) :
    matN1Paper p = Matrix.fromBlocks 0
      ((1 / p.D) • (p.g • (1 : Matrix (Fin 2) (Fin 2) ℝ) + p.matA +
        (p.a / p.D) • Matrix.vecMulVec p.vecB p.vecC))
      (1 : Matrix (Fin 2) (Fin 2) ℝ)
      ((1 / p.D) • (Matrix.vecMulVec p.vecB p.vecC + p.a • (1 : Matrix (Fin 2) (Fin 2) ℝ))) :=
  rfl

/-- Inverse gain-kernel `4 × 4` block state matrix
$N_2^{\mathrm{corr}} = \begin{bmatrix} 0 & \frac{1}{D}(g I + A + B K^\top) \\
I & \frac{a}{D} I \end{bmatrix}$ on `Fin 2 ⊕ Fin 2`. -/
noncomputable def matN2 (p : AxonParameters) (K : Fin 2 → ℝ) :
    Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks 0
    ((1 / p.D) • (p.g • (1 : Matrix (Fin 2) (Fin 2) ℝ) + p.matA + Matrix.vecMulVec p.vecB K))
    (1 : Matrix (Fin 2) (Fin 2) ℝ)
    ((p.a / p.D) • (1 : Matrix (Fin 2) (Fin 2) ℝ))

/-- Definitional unfolding of `matN2`. -/
theorem matN2_def (p : AxonParameters) (K : Fin 2 → ℝ) :
    matN2 p K = Matrix.fromBlocks 0
      ((1 / p.D) • (p.g • (1 : Matrix (Fin 2) (Fin 2) ℝ) + p.matA + Matrix.vecMulVec p.vecB K))
      (1 : Matrix (Fin 2) (Fin 2) ℝ)
      ((p.a / p.D) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) := rfl

/-- Initial `1 × 4` vector `[C^\top, K^\top - \frac{1}{D} C^\top B C^\top]` for `\eqref{phix}`. -/
noncomputable def phiInit (p : AxonParameters) (K : Fin 2 → ℝ) : Fin 2 ⊕ Fin 2 → ℝ :=
  Sum.elim p.vecC (K - ((p.vecC ⬝ᵥ p.vecB) / p.D) • p.vecC)

/-- Definitional unfolding of `phiInit`. -/
theorem phiInit_def (p : AxonParameters) (K : Fin 2 → ℝ) :
    phiInit p K = Sum.elim p.vecC (K - ((p.vecC ⬝ᵥ p.vecB) / p.D) • p.vecC) := rfl

/-- Augmented state vector `[\phi(s)^\top, \phi'(s)^\top]` for the forward gain kernel. -/
noncomputable def phiState (p : AxonParameters) (K : Fin 2 → ℝ) (s : ℝ) : Fin 2 ⊕ Fin 2 → ℝ :=
  phiInit p K ᵥ* NormedSpace.exp (s • matN1 p)

/-- Definitional unfolding of `phiState`. -/
theorem phiState_def (p : AxonParameters) (K : Fin 2 → ℝ) (s : ℝ) :
    phiState p K s = phiInit p K ᵥ* NormedSpace.exp (s • matN1 p) := rfl

/-- Forward gain kernel vector `\phi(s) \in \mathbb{R}^2` (`\eqref{phix}`). -/
noncomputable def phiKernel (p : AxonParameters) (K : Fin 2 → ℝ) (s : ℝ) : Fin 2 → ℝ :=
  fun i ↦ phiState p K s (Sum.inl i)

/-- Definitional unfolding of `phiKernel`. -/
theorem phiKernel_def (p : AxonParameters) (K : Fin 2 → ℝ) (s : ℝ) :
    phiKernel p K s = fun i ↦ phiState p K s (Sum.inl i) := rfl

/-- First derivative `\phi'(s) \in \mathbb{R}^2` of the forward gain kernel. -/
noncomputable def phiKernelDeriv (p : AxonParameters) (K : Fin 2 → ℝ) (s : ℝ) : Fin 2 → ℝ :=
  fun i ↦ phiState p K s (Sum.inr i)

/-- Definitional unfolding of `phiKernelDeriv`. -/
theorem phiKernelDeriv_def (p : AxonParameters) (K : Fin 2 → ℝ) (s : ℝ) :
    phiKernelDeriv p K s = fun i ↦ phiState p K s (Sum.inr i) := rfl

/-- Second derivative `\phi''(s) \in \mathbb{R}^2` of the forward gain kernel. -/
noncomputable def phiKernelSecondDeriv (p : AxonParameters) (K : Fin 2 → ℝ) (s : ℝ) : Fin 2 → ℝ :=
  fun i ↦ ((phiState p K s ᵥ* matN1 p) (Sum.inr i))

/-- Definitional unfolding of `phiKernelSecondDeriv`. -/
theorem phiKernelSecondDeriv_def (p : AxonParameters) (K : Fin 2 → ℝ) (s : ℝ) :
    phiKernelSecondDeriv p K s = fun i ↦ ((phiState p K s ᵥ* matN1 p) (Sum.inr i)) := rfl

/-- Forward backstepping Volterra kernel $k(x, y) := -\frac{1}{D} \phi(x - y)^\top B$
(``). -/
noncomputable def backsteppingKernel (p : AxonParameters) (K : Fin 2 → ℝ) (x y : ℝ) : ℝ :=
  -(1 / p.D) * (phiKernel p K (x - y) ⬝ᵥ p.vecB)

/-- Definitional unfolding of `backsteppingKernel`. -/
theorem backsteppingKernel_def (p : AxonParameters) (K : Fin 2 → ℝ) (x y : ℝ) :
    backsteppingKernel p K x y = -(1 / p.D) * (phiKernel p K (x - y) ⬝ᵥ p.vecB) := rfl

/-- Partial derivative $k_x(x, y) = -\frac{1}{D} \phi'(x - y)^\top B$. -/
noncomputable def backsteppingKernelX (p : AxonParameters) (K : Fin 2 → ℝ) (x y : ℝ) : ℝ :=
  -(1 / p.D) * (phiKernelDeriv p K (x - y) ⬝ᵥ p.vecB)

/-- Partial derivative $k_y(x, y) = \frac{1}{D} \phi'(x - y)^\top B$. -/
noncomputable def backsteppingKernelY (p : AxonParameters) (K : Fin 2 → ℝ) (x y : ℝ) : ℝ :=
  (1 / p.D) * (phiKernelDeriv p K (x - y) ⬝ᵥ p.vecB)

/-- Second partial derivative $k_{xx}(x, y) = -\frac{1}{D} \phi''(x - y)^\top B$. -/
noncomputable def backsteppingKernelXX (p : AxonParameters) (K : Fin 2 → ℝ) (x y : ℝ) : ℝ :=
  -(1 / p.D) * (phiKernelSecondDeriv p K (x - y) ⬝ᵥ p.vecB)

/-- Second partial derivative $k_{yy}(x, y) = -\frac{1}{D} \phi''(x - y)^\top B$. -/
noncomputable def backsteppingKernelYY (p : AxonParameters) (K : Fin 2 → ℝ) (x y : ℝ) : ℝ :=
  -(1 / p.D) * (phiKernelSecondDeriv p K (x - y) ⬝ᵥ p.vecB)

/-- Definitional unfolding of `backsteppingKernelX`. -/
theorem backsteppingKernelX_def (p : AxonParameters) (K : Fin 2 → ℝ) (x y : ℝ) :
    backsteppingKernelX p K x y = -(1 / p.D) * (phiKernelDeriv p K (x - y) ⬝ᵥ p.vecB) := rfl

/-- Definitional unfolding of `backsteppingKernelY`. -/
theorem backsteppingKernelY_def (p : AxonParameters) (K : Fin 2 → ℝ) (x y : ℝ) :
    backsteppingKernelY p K x y = (1 / p.D) * (phiKernelDeriv p K (x - y) ⬝ᵥ p.vecB) := rfl

/-- Definitional unfolding of `backsteppingKernelXX`. -/
theorem backsteppingKernelXX_def (p : AxonParameters) (K : Fin 2 → ℝ) (x y : ℝ) :
    backsteppingKernelXX p K x y = -(1 / p.D) * (phiKernelSecondDeriv p K (x - y) ⬝ᵥ p.vecB) :=
  rfl

/-- Definitional unfolding of `backsteppingKernelYY`. -/
theorem backsteppingKernelYY_def (p : AxonParameters) (K : Fin 2 → ℝ) (x y : ℝ) :
    backsteppingKernelYY p K x y = -(1 / p.D) * (phiKernelSecondDeriv p K (x - y) ⬝ᵥ p.vecB) :=
  rfl

/-- Initial `1 × 4` vector `[C^\top, K^\top]` for the inverse kernel `\varphi`. -/
noncomputable def invPhiInit (p : AxonParameters) (K : Fin 2 → ℝ) : Fin 2 ⊕ Fin 2 → ℝ :=
  Sum.elim p.vecC K

/-- Definitional unfolding of `invPhiInit`. -/
theorem invPhiInit_def (p : AxonParameters) (K : Fin 2 → ℝ) :
    invPhiInit p K = Sum.elim p.vecC K := rfl

/-- Augmented state vector `[\varphi(s)^\top, \varphi'(s)^\top]` for the inverse kernel. -/
noncomputable def invPhiState (p : AxonParameters) (K : Fin 2 → ℝ) (s : ℝ) : Fin 2 ⊕ Fin 2 → ℝ :=
  invPhiInit p K ᵥ* NormedSpace.exp (s • matN2 p K)

/-- Definitional unfolding of `invPhiState`. -/
theorem invPhiState_def (p : AxonParameters) (K : Fin 2 → ℝ) (s : ℝ) :
    invPhiState p K s = invPhiInit p K ᵥ* NormedSpace.exp (s • matN2 p K) := rfl

/-- Inverse gain kernel vector `\varphi(s) \in \mathbb{R}^2`. -/
noncomputable def invPhiKernel (p : AxonParameters) (K : Fin 2 → ℝ) (s : ℝ) : Fin 2 → ℝ :=
  fun i ↦ invPhiState p K s (Sum.inl i)

/-- Definitional unfolding of `invPhiKernel`. -/
theorem invPhiKernel_def (p : AxonParameters) (K : Fin 2 → ℝ) (s : ℝ) :
    invPhiKernel p K s = fun i ↦ invPhiState p K s (Sum.inl i) := rfl

/-- First derivative `\varphi'(s) \in \mathbb{R}^2` of the inverse gain kernel. -/
noncomputable def invPhiKernelDeriv (p : AxonParameters) (K : Fin 2 → ℝ) (s : ℝ) : Fin 2 → ℝ :=
  fun i ↦ invPhiState p K s (Sum.inr i)

/-- Definitional unfolding of `invPhiKernelDeriv`. -/
theorem invPhiKernelDeriv_def (p : AxonParameters) (K : Fin 2 → ℝ) (s : ℝ) :
    invPhiKernelDeriv p K s = fun i ↦ invPhiState p K s (Sum.inr i) := rfl

/-- Second derivative `\varphi''(s) \in \mathbb{R}^2` of the inverse gain kernel. -/
noncomputable def invPhiKernelSecondDeriv (p : AxonParameters) (K : Fin 2 → ℝ) (s : ℝ) :
    Fin 2 → ℝ :=
  fun i ↦ ((invPhiState p K s ᵥ* matN2 p K) (Sum.inr i))

/-- Definitional unfolding of `invPhiKernelSecondDeriv`. -/
theorem invPhiKernelSecondDeriv_def (p : AxonParameters) (K : Fin 2 → ℝ) (s : ℝ) :
    invPhiKernelSecondDeriv p K s = fun i ↦ ((invPhiState p K s ᵥ* matN2 p K) (Sum.inr i)) := rfl

/-- Inverse backstepping Volterra kernel $q(x, y) := -\frac{1}{D} \varphi(x - y)^\top B$
(``--``). -/
noncomputable def invBacksteppingKernel (p : AxonParameters) (K : Fin 2 → ℝ) (x y : ℝ) : ℝ :=
  -(1 / p.D) * (invPhiKernel p K (x - y) ⬝ᵥ p.vecB)

/-- Definitional unfolding of `invBacksteppingKernel`. -/
theorem invBacksteppingKernel_def (p : AxonParameters) (K : Fin 2 → ℝ) (x y : ℝ) :
    invBacksteppingKernel p K x y = -(1 / p.D) * (invPhiKernel p K (x - y) ⬝ᵥ p.vecB) := rfl

/-- Partial derivative $q_x(x, y) = -\frac{1}{D} \varphi'(x - y)^\top B$. -/
noncomputable def invBacksteppingKernelX (p : AxonParameters) (K : Fin 2 → ℝ) (x y : ℝ) : ℝ :=
  -(1 / p.D) * (invPhiKernelDeriv p K (x - y) ⬝ᵥ p.vecB)

/-- Partial derivative $q_y(x, y) = \frac{1}{D} \varphi'(x - y)^\top B$. -/
noncomputable def invBacksteppingKernelY (p : AxonParameters) (K : Fin 2 → ℝ) (x y : ℝ) : ℝ :=
  (1 / p.D) * (invPhiKernelDeriv p K (x - y) ⬝ᵥ p.vecB)

/-- Second partial derivative $q_{xx}(x, y) = -\frac{1}{D} \varphi''(x - y)^\top B$. -/
noncomputable def invBacksteppingKernelXX (p : AxonParameters) (K : Fin 2 → ℝ) (x y : ℝ) : ℝ :=
  -(1 / p.D) * (invPhiKernelSecondDeriv p K (x - y) ⬝ᵥ p.vecB)

/-- Second partial derivative $q_{yy}(x, y) = -\frac{1}{D} \varphi''(x - y)^\top B$. -/
noncomputable def invBacksteppingKernelYY (p : AxonParameters) (K : Fin 2 → ℝ) (x y : ℝ) : ℝ :=
  -(1 / p.D) * (invPhiKernelSecondDeriv p K (x - y) ⬝ᵥ p.vecB)

/-- Definitional unfolding of `invBacksteppingKernelX`. -/
theorem invBacksteppingKernelX_def (p : AxonParameters) (K : Fin 2 → ℝ) (x y : ℝ) :
    invBacksteppingKernelX p K x y = -(1 / p.D) * (invPhiKernelDeriv p K (x - y) ⬝ᵥ p.vecB) :=
  rfl

/-- Definitional unfolding of `invBacksteppingKernelY`. -/
theorem invBacksteppingKernelY_def (p : AxonParameters) (K : Fin 2 → ℝ) (x y : ℝ) :
    invBacksteppingKernelY p K x y = (1 / p.D) * (invPhiKernelDeriv p K (x - y) ⬝ᵥ p.vecB) := rfl

/-- Definitional unfolding of `invBacksteppingKernelXX`. -/
theorem invBacksteppingKernelXX_def (p : AxonParameters) (K : Fin 2 → ℝ) (x y : ℝ) :
    invBacksteppingKernelXX p K x y =
      -(1 / p.D) * (invPhiKernelSecondDeriv p K (x - y) ⬝ᵥ p.vecB) := rfl

/-- Definitional unfolding of `invBacksteppingKernelYY`. -/
theorem invBacksteppingKernelYY_def (p : AxonParameters) (K : Fin 2 → ℝ) (x y : ℝ) :
    invBacksteppingKernelYY p K x y =
      -(1 / p.D) * (invPhiKernelSecondDeriv p K (x - y) ⬝ᵥ p.vecB) := rfl

end KernelDefinitions

/-! ### 3. Gain Kernel Derivatives, ODEs, and PDE Matching Identities -/

section KernelIdentities

private lemma continuous_exp_smul_block (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) :
    Continuous fun s : ℝ ↦ NormedSpace.exp (s • M) := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℚ (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) := .restrictScalars ℚ ℝ _
  exact NormedSpace.exp_continuous.comp (continuous_id.smul continuous_const)

private lemma continuous_const_vecMul {α ι κ : Type*} [TopologicalSpace α] [Fintype ι]
    (v : ι → ℝ) {f : α → Matrix ι κ ℝ} (hf : Continuous f) :
    Continuous fun x ↦ v ᵥ* f x := by
  refine continuous_pi fun j ↦ ?_
  simp only [Matrix.vecMul, dotProduct]
  fun_prop

private lemma continuous_vecMul_const {α ι κ : Type*} [TopologicalSpace α] [Fintype ι]
    {f : α → ι → ℝ} (hf : Continuous f) (M : Matrix ι κ ℝ) :
    Continuous fun x ↦ f x ᵥ* M := by
  refine continuous_pi fun j ↦ ?_
  simp only [Matrix.vecMul, dotProduct]
  fun_prop

private lemma hasDerivAt_exp_smul_block (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • M)) (NormedSpace.exp (s • M) * M) s := by
  open scoped Matrix.Norms.L2Operator in
  let : NormedAlgebra ℚ (Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) := .restrictScalars ℚ ℝ _
  exact hasDerivAt_exp_smul_const M s

private lemma hasDerivAt_vecMul_exp (v₀ : Fin 2 ⊕ Fin 2 → ℝ)
    (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ v₀ ᵥ* NormedSpace.exp (r • M))
      ((v₀ ᵥ* NormedSpace.exp (s • M)) ᵥ* M) s := by
  open scoped Matrix.Norms.L2Operator in
  let L : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ →L[ℝ] (Fin 2 ⊕ Fin 2 → ℝ) :=
    { toFun := fun E ↦ v₀ ᵥ* E
      map_add' := fun A B ↦ Matrix.vecMul_add A B v₀
      map_smul' := fun c A ↦ Matrix.vecMul_smul v₀ c A
      cont := continuous_const_vecMul v₀ continuous_id }
  have h := L.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_block M s)
  refine h.congr_deriv ?_
  change v₀ ᵥ* (NormedSpace.exp (s • M) * M) = (v₀ ᵥ* NormedSpace.exp (s • M)) ᵥ* M
  ext j
  simp only [Matrix.vecMul, Matrix.mul_apply, dotProduct]
  simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

private lemma hasDerivAt_vecMul_exp_mul (v₀ : Fin 2 ⊕ Fin 2 → ℝ)
    (M : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (v₀ ᵥ* NormedSpace.exp (r • M)) ᵥ* M)
      (((v₀ ᵥ* NormedSpace.exp (s • M)) ᵥ* M) ᵥ* M) s := by
  let L : (Fin 2 ⊕ Fin 2 → ℝ) →L[ℝ] (Fin 2 ⊕ Fin 2 → ℝ) :=
    { toFun := fun x ↦ x ᵥ* M
      map_add' := fun a b ↦ Matrix.add_vecMul M a b
      map_smul' := fun c a ↦ Matrix.smul_vecMul c a M
      cont := continuous_vecMul_const continuous_id M }
  exact L.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_vecMul_exp v₀ M s)

@[simp] theorem phiKernel_zero (p : AxonParameters) (K : Fin 2 → ℝ) :
    phiKernel p K 0 = p.vecC := by
  ext i
  simp [phiKernel_def, phiState_def, phiInit_def]

@[simp] theorem phiKernelDeriv_zero (p : AxonParameters) (K : Fin 2 → ℝ) :
    phiKernelDeriv p K 0 = K - ((p.vecC ⬝ᵥ p.vecB) / p.D) • p.vecC := by
  ext i
  simp [phiKernelDeriv_def, phiState_def, phiInit_def]

@[simp] theorem invPhiKernel_zero (p : AxonParameters) (K : Fin 2 → ℝ) :
    invPhiKernel p K 0 = p.vecC := by
  ext i
  simp [invPhiKernel_def, invPhiState_def, invPhiInit_def]

@[simp] theorem invPhiKernelDeriv_zero (p : AxonParameters) (K : Fin 2 → ℝ) :
    invPhiKernelDeriv p K 0 = K := by
  ext i
  simp [invPhiKernelDeriv_def, invPhiState_def, invPhiInit_def]

/-- Initial slope identity `\phi'(0)^\top = -\frac{1}{D} C^\top B C^\top + K^\top`
(``). -/
theorem phiKernelDeriv_zero_eq (p : AxonParameters) (K : Fin 2 → ℝ) :
    phiKernelDeriv p K 0 = K - ((p.vecC ⬝ᵥ p.vecB) / p.D) • p.vecC :=
  phiKernelDeriv_zero p K

/-- Algebraic outer-product identity `w ᵥ* vecMulVec u v = (w ⬝ᵥ u) • v`. -/
theorem vecMul_vecMulVec {m n : Type*} [Fintype m] (w u : m → ℝ) (v : n → ℝ) :
    w ᵥ* Matrix.vecMulVec u v = (w ⬝ᵥ u) • v := by
  ext j
  simp [Matrix.vecMul, Matrix.vecMulVec_apply, dotProduct, Finset.sum_mul, mul_assoc]

/-- Continuity of `phiKernel p K`. -/
theorem continuous_phiKernel (p : AxonParameters) (K : Fin 2 → ℝ) :
    Continuous (phiKernel p K) :=
  continuous_pi fun i ↦ (continuous_apply (Sum.inl i)).comp
    (continuous_const_vecMul (phiInit p K) (continuous_exp_smul_block (matN1 p)))

/-- Continuity of `phiKernelDeriv p K`. -/
theorem continuous_phiKernelDeriv (p : AxonParameters) (K : Fin 2 → ℝ) :
    Continuous (phiKernelDeriv p K) :=
  continuous_pi fun i ↦ (continuous_apply (Sum.inr i)).comp
    (continuous_const_vecMul (phiInit p K) (continuous_exp_smul_block (matN1 p)))

/-- Continuity of `phiKernelSecondDeriv p K`. -/
theorem continuous_phiKernelSecondDeriv (p : AxonParameters) (K : Fin 2 → ℝ) :
    Continuous (phiKernelSecondDeriv p K) :=
  continuous_pi fun i ↦ (continuous_apply (Sum.inr i)).comp
    (continuous_vecMul_const
      (continuous_const_vecMul (phiInit p K) (continuous_exp_smul_block (matN1 p))) (matN1 p))

/-- Continuity of `invPhiKernel p K`. -/
theorem continuous_invPhiKernel (p : AxonParameters) (K : Fin 2 → ℝ) :
    Continuous (invPhiKernel p K) :=
  continuous_pi fun i ↦ (continuous_apply (Sum.inl i)).comp
    (continuous_const_vecMul (invPhiInit p K) (continuous_exp_smul_block (matN2 p K)))

/-- Continuity of `invPhiKernelDeriv p K`. -/
theorem continuous_invPhiKernelDeriv (p : AxonParameters) (K : Fin 2 → ℝ) :
    Continuous (invPhiKernelDeriv p K) :=
  continuous_pi fun i ↦ (continuous_apply (Sum.inr i)).comp
    (continuous_const_vecMul (invPhiInit p K) (continuous_exp_smul_block (matN2 p K)))

/-- Continuity of `invPhiKernelSecondDeriv p K`. -/
theorem continuous_invPhiKernelSecondDeriv (p : AxonParameters) (K : Fin 2 → ℝ) :
    Continuous (invPhiKernelSecondDeriv p K) :=
  continuous_pi fun i ↦ (continuous_apply (Sum.inr i)).comp
    (continuous_vecMul_const
      (continuous_const_vecMul (invPhiInit p K) (continuous_exp_smul_block (matN2 p K)))
      (matN2 p K))

/-- Global differentiability of `phiKernel` with derivative `phiKernelDeriv`. -/
theorem hasDerivAt_phiKernel (p : AxonParameters) (K : Fin 2 → ℝ) (s : ℝ) :
    HasDerivAt (phiKernel p K) (phiKernelDeriv p K s) s := by
  rw [hasDerivAt_pi]
  intro i
  have h := (hasDerivAt_pi.1 (hasDerivAt_vecMul_exp (phiInit p K) (matN1 p) s)) (Sum.inl i)
  refine h.congr_deriv ?_
  change ((phiState p K s ᵥ* matN1 p) (Sum.inl i)) = phiKernelDeriv p K s i
  rw [matN1_def, Matrix.vecMul_fromBlocks]
  simp [phiKernelDeriv_def]

/-- Global differentiability of `phiKernelDeriv` with derivative `phiKernelSecondDeriv`. -/
theorem hasDerivAt_phiKernelDeriv (p : AxonParameters) (K : Fin 2 → ℝ) (s : ℝ) :
    HasDerivAt (phiKernelDeriv p K) (phiKernelSecondDeriv p K s) s := by
  rw [hasDerivAt_pi]
  intro i
  exact (hasDerivAt_pi.1 (hasDerivAt_vecMul_exp (phiInit p K) (matN1 p) s)) (Sum.inr i)

/-- Global differentiability of `phiKernelSecondDeriv`. -/
theorem differentiable_phiKernelSecondDeriv (p : AxonParameters) (K : Fin 2 → ℝ) :
    Differentiable ℝ (phiKernelSecondDeriv p K) := by
  intro s
  rw [differentiableAt_pi]
  intro i
  exact ((hasDerivAt_pi.1 (hasDerivAt_vecMul_exp_mul (phiInit p K) (matN1 p) s))
    (Sum.inr i)).differentiableAt

private lemma phiKernelSecondDeriv_eq (p : AxonParameters) (K : Fin 2 → ℝ) (s : ℝ) :
    phiKernelSecondDeriv p K s =
      (1 / p.D) • (phiKernel p K s ᵥ* (p.g • (1 : Matrix (Fin 2) (Fin 2) ℝ) + p.matA +
          (p.a / p.D) • Matrix.vecMulVec p.vecB p.vecC) +
        phiKernelDeriv p K s ᵥ*
          (p.a • (1 : Matrix (Fin 2) (Fin 2) ℝ) - Matrix.vecMulVec p.vecB p.vecC)) := by
  ext i
  rw [phiKernelSecondDeriv_def]
  dsimp only
  rw [matN1_def, Matrix.vecMul_fromBlocks, Sum.elim_inr]
  have hcomp : (phiState p K s ∘ Sum.inl) = phiKernel p K s := rfl
  have hcomp' : (phiState p K s ∘ Sum.inr) = phiKernelDeriv p K s := rfl
  rw [hcomp, hcomp', Matrix.vecMul_smul, Matrix.vecMul_smul]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Corrected forward gain-kernel ODE (``):
`D \phi''(s)^\top + \phi'(s)^\top (B C^\top - a I) - \phi(s)^\top (g I + A + (a/D) B C^\top) = 0`.
-/
theorem phiKernel_ode (p : AxonParameters) (K : Fin 2 → ℝ) (hD : p.D ≠ 0) (s : ℝ) :
    p.D • phiKernelSecondDeriv p K s +
        phiKernelDeriv p K s ᵥ*
          (Matrix.vecMulVec p.vecB p.vecC - p.a • (1 : Matrix (Fin 2) (Fin 2) ℝ)) -
        phiKernel p K s ᵥ*
          (p.g • (1 : Matrix (Fin 2) (Fin 2) ℝ) + p.matA +
            (p.a / p.D) • Matrix.vecMulVec p.vecB p.vecC) = 0 := by
  rw [phiKernelSecondDeriv_eq, smul_smul, mul_one_div_cancel hD, one_smul]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply, Matrix.vecMul_sub, Matrix.vecMul_smul]
  ring

/-- Global differentiability of `invPhiKernel` with derivative `invPhiKernelDeriv`. -/
theorem hasDerivAt_invPhiKernel (p : AxonParameters) (K : Fin 2 → ℝ) (s : ℝ) :
    HasDerivAt (invPhiKernel p K) (invPhiKernelDeriv p K s) s := by
  rw [hasDerivAt_pi]
  intro i
  have h := (hasDerivAt_pi.1 (hasDerivAt_vecMul_exp (invPhiInit p K) (matN2 p K) s)) (Sum.inl i)
  refine h.congr_deriv ?_
  change ((invPhiState p K s ᵥ* matN2 p K) (Sum.inl i)) = invPhiKernelDeriv p K s i
  rw [matN2_def, Matrix.vecMul_fromBlocks]
  simp [invPhiKernelDeriv_def]

/-- Global differentiability of `invPhiKernelDeriv` with derivative `invPhiKernelSecondDeriv`. -/
theorem hasDerivAt_invPhiKernelDeriv (p : AxonParameters) (K : Fin 2 → ℝ) (s : ℝ) :
    HasDerivAt (invPhiKernelDeriv p K) (invPhiKernelSecondDeriv p K s) s := by
  rw [hasDerivAt_pi]
  intro i
  exact (hasDerivAt_pi.1 (hasDerivAt_vecMul_exp (invPhiInit p K) (matN2 p K) s)) (Sum.inr i)

/-- Global differentiability of `invPhiKernelSecondDeriv`. -/
theorem differentiable_invPhiKernelSecondDeriv (p : AxonParameters) (K : Fin 2 → ℝ) :
    Differentiable ℝ (invPhiKernelSecondDeriv p K) := by
  intro s
  rw [differentiableAt_pi]
  intro i
  exact ((hasDerivAt_pi.1 (hasDerivAt_vecMul_exp_mul (invPhiInit p K) (matN2 p K) s))
    (Sum.inr i)).differentiableAt

private lemma invPhiKernelSecondDeriv_eq (p : AxonParameters) (K : Fin 2 → ℝ) (s : ℝ) :
    invPhiKernelSecondDeriv p K s =
      (1 / p.D) • (invPhiKernel p K s ᵥ*
          (p.g • (1 : Matrix (Fin 2) (Fin 2) ℝ) + p.matA + Matrix.vecMulVec p.vecB K) +
        p.a • invPhiKernelDeriv p K s) := by
  ext i
  rw [invPhiKernelSecondDeriv_def]
  dsimp only
  rw [matN2_def, Matrix.vecMul_fromBlocks, Sum.elim_inr]
  have hcomp : (invPhiState p K s ∘ Sum.inl) = invPhiKernel p K s := rfl
  have hcomp' : (invPhiState p K s ∘ Sum.inr) = invPhiKernelDeriv p K s := rfl
  rw [hcomp, hcomp', Matrix.vecMul_smul, Matrix.vecMul_smul, Matrix.vecMul_one]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Corrected inverse gain-kernel ODE (``):
`D \varphi''(s)^\top - a \varphi'(s)^\top - \varphi(s)^\top (g I + A + B K^\top) = 0`. -/
theorem invPhiKernel_ode (p : AxonParameters) (K : Fin 2 → ℝ) (hD : p.D ≠ 0) (s : ℝ) :
    p.D • invPhiKernelSecondDeriv p K s - p.a • invPhiKernelDeriv p K s -
        invPhiKernel p K s ᵥ*
          (p.g • (1 : Matrix (Fin 2) (Fin 2) ℝ) + p.matA + Matrix.vecMulVec p.vecB K) = 0 := by
  rw [invPhiKernelSecondDeriv_eq, smul_smul, mul_one_div_cancel hD, one_smul]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
  ring

private lemma hasDerivAt_dotProduct_const {f f' : ℝ → Fin 2 → ℝ} (b : Fin 2 → ℝ) {s : ℝ}
    (hf : HasDerivAt f (f' s) s) :
    HasDerivAt (fun r ↦ f r ⬝ᵥ b) (f' s ⬝ᵥ b) s := by
  have hd : (fun r ↦ f r ⬝ᵥ b) = fun r ↦ f r 0 * b 0 + f r 1 * b 1 := by
    ext r; simp [dotProduct, Fin.sum_univ_two]
  rw [hd]
  have h0 := (hasDerivAt_pi.1 hf 0).mul_const (b 0)
  have h1 := (hasDerivAt_pi.1 hf 1).mul_const (b 1)
  refine (h0.add h1).congr_deriv ?_
  simp [dotProduct, Fin.sum_univ_two]

/-- Spatial partial derivative of `backsteppingKernel` wrt `x`. -/
theorem hasDerivAt_backsteppingKernel_fst (p : AxonParameters) (K : Fin 2 → ℝ) (x y : ℝ) :
    HasDerivAt (fun r ↦ backsteppingKernel p K r y) (backsteppingKernelX p K x y) x := by
  have hc := (hasDerivAt_dotProduct_const p.vecB (hasDerivAt_phiKernel p K (x - y))).comp x
    ((hasDerivAt_id x).sub_const y)
  have hfun : (fun r ↦ backsteppingKernel p K r y) =
      fun r ↦ -(1 / p.D) * (phiKernel p K (r - y) ⬝ᵥ p.vecB) := by
    ext r; exact backsteppingKernel_def p K r y
  rw [hfun]
  refine (hc.const_mul (-(1 / p.D))).congr_deriv ?_
  rw [backsteppingKernelX_def]; simp

/-- Spatial partial derivative of `backsteppingKernel` wrt `y`. -/
theorem hasDerivAt_backsteppingKernel_snd (p : AxonParameters) (K : Fin 2 → ℝ) (x y : ℝ) :
    HasDerivAt (fun r ↦ backsteppingKernel p K x r) (backsteppingKernelY p K x y) y := by
  have hc := (hasDerivAt_dotProduct_const p.vecB (hasDerivAt_phiKernel p K (x - y))).comp y
    ((hasDerivAt_const y x).sub (hasDerivAt_id y))
  have hfun : (fun r ↦ backsteppingKernel p K x r) =
      fun r ↦ -(1 / p.D) * (phiKernel p K (x - r) ⬝ᵥ p.vecB) := by
    ext r; exact backsteppingKernel_def p K x r
  rw [hfun]
  refine (hc.const_mul (-(1 / p.D))).congr_deriv ?_
  rw [backsteppingKernelY_def]; simp

/-- Second spatial partial derivative of `backsteppingKernel` wrt `x`. -/
theorem hasDerivAt_backsteppingKernelX_fst (p : AxonParameters) (K : Fin 2 → ℝ) (x y : ℝ) :
    HasDerivAt (fun r ↦ backsteppingKernelX p K r y) (backsteppingKernelXX p K x y) x := by
  have hc := (hasDerivAt_dotProduct_const p.vecB (hasDerivAt_phiKernelDeriv p K (x - y))).comp x
    ((hasDerivAt_id x).sub_const y)
  have hfun : (fun r ↦ backsteppingKernelX p K r y) =
      fun r ↦ -(1 / p.D) * (phiKernelDeriv p K (r - y) ⬝ᵥ p.vecB) := by
    ext r; exact backsteppingKernelX_def p K r y
  rw [hfun]
  refine (hc.const_mul (-(1 / p.D))).congr_deriv ?_
  rw [backsteppingKernelXX_def]; simp

/-- Second spatial partial derivative of `backsteppingKernel` wrt `y`. -/
theorem hasDerivAt_backsteppingKernelY_snd (p : AxonParameters) (K : Fin 2 → ℝ) (x y : ℝ) :
    HasDerivAt (fun r ↦ backsteppingKernelY p K x r) (backsteppingKernelYY p K x y) y := by
  have hc := (hasDerivAt_dotProduct_const p.vecB (hasDerivAt_phiKernelDeriv p K (x - y))).comp y
    ((hasDerivAt_const y x).sub (hasDerivAt_id y))
  have hfun : (fun r ↦ backsteppingKernelY p K x r) =
      fun r ↦ (1 / p.D) * (phiKernelDeriv p K (x - r) ⬝ᵥ p.vecB) := by
    ext r; exact backsteppingKernelY_def p K x r
  rw [hfun]
  refine (hc.const_mul (1 / p.D)).congr_deriv ?_
  rw [backsteppingKernelYY_def]; simp

/-- Hyperbolic Goursat PDE ``: `k_{xx} - k_{yy} = (a/D)(k_x + k_y)`. -/
theorem backsteppingKernel_pde (p : AxonParameters) (K : Fin 2 → ℝ) (x y : ℝ) :
    backsteppingKernelXX p K x y - backsteppingKernelYY p K x y =
      (p.a / p.D) * (backsteppingKernelX p K x y + backsteppingKernelY p K x y) := by
  rw [backsteppingKernelXX_def, backsteppingKernelYY_def, backsteppingKernelX_def,
    backsteppingKernelY_def]
  ring

/-- Diagonal boundary condition ``: `k_x(x, x) + k_y(x, x) = 0`. -/
theorem backsteppingKernel_diag (p : AxonParameters) (K : Fin 2 → ℝ) (x : ℝ) :
    backsteppingKernelX p K x x + backsteppingKernelY p K x x = 0 := by
  rw [backsteppingKernelX_def, backsteppingKernelY_def]; ring

/-- Right boundary condition ``: `k(x, l) = -(1/D) \phi(x - l)^\top B`. -/
theorem backsteppingKernel_right (p : AxonParameters) (K : Fin 2 → ℝ) (x l : ℝ) :
    backsteppingKernel p K x l = -(1 / p.D) * (phiKernel p K (x - l) ⬝ᵥ p.vecB) := rfl

/-- Spatial partial derivative of `invBacksteppingKernel` wrt `x`. -/
theorem hasDerivAt_invBacksteppingKernel_fst (p : AxonParameters) (K : Fin 2 → ℝ) (x y : ℝ) :
    HasDerivAt (fun r ↦ invBacksteppingKernel p K r y) (invBacksteppingKernelX p K x y) x := by
  have hc := (hasDerivAt_dotProduct_const p.vecB (hasDerivAt_invPhiKernel p K (x - y))).comp x
    ((hasDerivAt_id x).sub_const y)
  have hfun : (fun r ↦ invBacksteppingKernel p K r y) =
      fun r ↦ -(1 / p.D) * (invPhiKernel p K (r - y) ⬝ᵥ p.vecB) := by
    ext r; exact invBacksteppingKernel_def p K r y
  rw [hfun]
  refine (hc.const_mul (-(1 / p.D))).congr_deriv ?_
  rw [invBacksteppingKernelX_def]; simp

/-- Spatial partial derivative of `invBacksteppingKernel` wrt `y`. -/
theorem hasDerivAt_invBacksteppingKernel_snd (p : AxonParameters) (K : Fin 2 → ℝ) (x y : ℝ) :
    HasDerivAt (fun r ↦ invBacksteppingKernel p K x r) (invBacksteppingKernelY p K x y) y := by
  have hc := (hasDerivAt_dotProduct_const p.vecB (hasDerivAt_invPhiKernel p K (x - y))).comp y
    ((hasDerivAt_const y x).sub (hasDerivAt_id y))
  have hfun : (fun r ↦ invBacksteppingKernel p K x r) =
      fun r ↦ -(1 / p.D) * (invPhiKernel p K (x - r) ⬝ᵥ p.vecB) := by
    ext r; exact invBacksteppingKernel_def p K x r
  rw [hfun]
  refine (hc.const_mul (-(1 / p.D))).congr_deriv ?_
  rw [invBacksteppingKernelY_def]; simp

/-- Spatial partial derivative of `invBacksteppingKernelX` wrt `x`. -/
theorem hasDerivAt_invBacksteppingKernelX_fst (p : AxonParameters) (K : Fin 2 → ℝ) (x y : ℝ) :
    HasDerivAt (fun r ↦ invBacksteppingKernelX p K r y) (invBacksteppingKernelXX p K x y) x := by
  have hc := (hasDerivAt_dotProduct_const p.vecB
    (hasDerivAt_invPhiKernelDeriv p K (x - y))).comp x ((hasDerivAt_id x).sub_const y)
  have hfun : (fun r ↦ invBacksteppingKernelX p K r y) =
      fun r ↦ -(1 / p.D) * (invPhiKernelDeriv p K (r - y) ⬝ᵥ p.vecB) := by
    ext r; exact invBacksteppingKernelX_def p K r y
  rw [hfun]
  refine (hc.const_mul (-(1 / p.D))).congr_deriv ?_
  rw [invBacksteppingKernelXX_def]; simp

/-- Hyperbolic Goursat PDE ``: `q_{xx} - q_{yy} = (a/D)(q_x + q_y)`. -/
theorem invBacksteppingKernel_pde (p : AxonParameters) (K : Fin 2 → ℝ) (x y : ℝ) :
    invBacksteppingKernelXX p K x y - invBacksteppingKernelYY p K x y =
      (p.a / p.D) * (invBacksteppingKernelX p K x y + invBacksteppingKernelY p K x y) := by
  rw [invBacksteppingKernelXX_def, invBacksteppingKernelYY_def, invBacksteppingKernelX_def,
    invBacksteppingKernelY_def]
  ring

/-- Diagonal boundary condition: `q_x(x, x) + q_y(x, x) = 0`. -/
theorem invBacksteppingKernel_diag (p : AxonParameters) (K : Fin 2 → ℝ) (x : ℝ) :
    invBacksteppingKernelX p K x x + invBacksteppingKernelY p K x x = 0 := by
  rw [invBacksteppingKernelX_def, invBacksteppingKernelY_def]; ring

/-- Right boundary condition: `q(x, l) = -(1/D) \varphi(x - l)^\top B`. -/
theorem invBacksteppingKernel_right (p : AxonParameters) (K : Fin 2 → ℝ) (x l : ℝ) :
    invBacksteppingKernel p K x l = -(1 / p.D) * (invPhiKernel p K (x - l) ⬝ᵥ p.vecB) := rfl

end KernelIdentities

/-! ### 4. Continuity of Scalar Kernels and Uniform Bounds on `[0, lbar]` -/

section KernelBounds

/-- Continuity of `(x, y) ↦ backsteppingKernel p K x y`. -/
theorem continuous_backsteppingKernel (p : AxonParameters) (K : Fin 2 → ℝ) :
    Continuous fun q : ℝ × ℝ ↦ backsteppingKernel p K q.1 q.2 := by
  have hfun : (fun q : ℝ × ℝ ↦ backsteppingKernel p K q.1 q.2) =
      fun q ↦ -(1 / p.D) * (phiKernel p K (q.1 - q.2) ⬝ᵥ p.vecB) := by
    ext q; exact backsteppingKernel_def p K q.1 q.2
  rw [hfun]
  exact continuous_const.mul
    (((continuous_phiKernel p K).comp (continuous_fst.sub continuous_snd)).dotProduct
      continuous_const)

/-- Continuity of `(x, y) ↦ backsteppingKernelX p K x y`. -/
theorem continuous_backsteppingKernelX (p : AxonParameters) (K : Fin 2 → ℝ) :
    Continuous fun q : ℝ × ℝ ↦ backsteppingKernelX p K q.1 q.2 := by
  have hfun : (fun q : ℝ × ℝ ↦ backsteppingKernelX p K q.1 q.2) =
      fun q ↦ -(1 / p.D) * (phiKernelDeriv p K (q.1 - q.2) ⬝ᵥ p.vecB) := by
    ext q; exact backsteppingKernelX_def p K q.1 q.2
  rw [hfun]
  exact continuous_const.mul
    (((continuous_phiKernelDeriv p K).comp (continuous_fst.sub continuous_snd)).dotProduct
      continuous_const)

/-- Continuity of `(x, y) ↦ invBacksteppingKernel p K x y`. -/
theorem continuous_invBacksteppingKernel (p : AxonParameters) (K : Fin 2 → ℝ) :
    Continuous fun q : ℝ × ℝ ↦ invBacksteppingKernel p K q.1 q.2 := by
  have hfun : (fun q : ℝ × ℝ ↦ invBacksteppingKernel p K q.1 q.2) =
      fun q ↦ -(1 / p.D) * (invPhiKernel p K (q.1 - q.2) ⬝ᵥ p.vecB) := by
    ext q; exact invBacksteppingKernel_def p K q.1 q.2
  rw [hfun]
  exact continuous_const.mul
    (((continuous_invPhiKernel p K).comp (continuous_fst.sub continuous_snd)).dotProduct
      continuous_const)

/-- Continuity of `(x, y) ↦ invBacksteppingKernelX p K x y`. -/
theorem continuous_invBacksteppingKernelX (p : AxonParameters) (K : Fin 2 → ℝ) :
    Continuous fun q : ℝ × ℝ ↦ invBacksteppingKernelX p K q.1 q.2 := by
  have hfun : (fun q : ℝ × ℝ ↦ invBacksteppingKernelX p K q.1 q.2) =
      fun q ↦ -(1 / p.D) * (invPhiKernelDeriv p K (q.1 - q.2) ⬝ᵥ p.vecB) := by
    ext q; exact invBacksteppingKernelX_def p K q.1 q.2
  rw [hfun]
  exact continuous_const.mul
    (((continuous_invPhiKernelDeriv p K).comp (continuous_fst.sub continuous_snd)).dotProduct
      continuous_const)

/-- Continuity of `(x, y) ↦ invBacksteppingKernelXX p K x y`. -/
theorem continuous_invBacksteppingKernelXX (p : AxonParameters) (K : Fin 2 → ℝ) :
    Continuous fun q : ℝ × ℝ ↦ invBacksteppingKernelXX p K q.1 q.2 := by
  have hfun : (fun q : ℝ × ℝ ↦ invBacksteppingKernelXX p K q.1 q.2) =
      fun q ↦ -(1 / p.D) * (invPhiKernelSecondDeriv p K (q.1 - q.2) ⬝ᵥ p.vecB) := by
    ext q; exact invBacksteppingKernelXX_def p K q.1 q.2
  rw [hfun]
  exact continuous_const.mul
    (((continuous_invPhiKernelSecondDeriv p K).comp
      (continuous_fst.sub continuous_snd)).dotProduct continuous_const)

/-- Coupling vector $\phi'(s) - k(s, 0) C = \phi'(s) + \frac{1}{D} (\phi(s) \cdot B) C$
generating the nonlinear target PDE term $F(x, X(t)) = (\phi'(x - l(t))^\top -
k(x, l(t)) C^\top) X(t)$ (``). -/
noncomputable def targetForcingVec (p : AxonParameters) (K : Fin 2 → ℝ) (s : ℝ) : Fin 2 → ℝ :=
  phiKernelDeriv p K s + ((1 / p.D) * (phiKernel p K s ⬝ᵥ p.vecB)) • p.vecC

/-- Spatial derivative of `targetForcingVec` wrt `s`. -/
noncomputable def targetForcingVecDeriv (p : AxonParameters) (K : Fin 2 → ℝ) (s : ℝ) :
    Fin 2 → ℝ :=
  phiKernelSecondDeriv p K s + ((1 / p.D) * (phiKernelDeriv p K s ⬝ᵥ p.vecB)) • p.vecC

/-- Definitional unfolding of `targetForcingVec`. -/
theorem targetForcingVec_def (p : AxonParameters) (K : Fin 2 → ℝ) (s : ℝ) :
    targetForcingVec p K s =
      phiKernelDeriv p K s + ((1 / p.D) * (phiKernel p K s ⬝ᵥ p.vecB)) • p.vecC := rfl

/-- Definitional unfolding of `targetForcingVecDeriv`. -/
theorem targetForcingVecDeriv_def (p : AxonParameters) (K : Fin 2 → ℝ) (s : ℝ) :
    targetForcingVecDeriv p K s =
      phiKernelSecondDeriv p K s + ((1 / p.D) * (phiKernelDeriv p K s ⬝ᵥ p.vecB)) • p.vecC := rfl

/-- Evaluation identity: `targetForcingVec p K (x - l) ⬝ᵥ X = (phi'(x - l)ᵀ - k(x, l) Cᵀ) X`. -/
theorem targetForcingVec_dotProduct (p : AxonParameters) (K : Fin 2 → ℝ) (x l : ℝ)
    (X : Fin 2 → ℝ) :
    targetForcingVec p K (x - l) ⬝ᵥ X =
      phiKernelDeriv p K (x - l) ⬝ᵥ X - backsteppingKernel p K x l * (p.vecC ⬝ᵥ X) := by
  rw [targetForcingVec_def, backsteppingKernel_def, add_dotProduct, smul_dotProduct, smul_eq_mul]
  ring

/-- Global derivative of `targetForcingVec` is `targetForcingVecDeriv`. -/
theorem hasDerivAt_targetForcingVec (p : AxonParameters) (K : Fin 2 → ℝ) (s : ℝ) :
    HasDerivAt (targetForcingVec p K) (targetForcingVecDeriv p K s) s := by
  have h1 := hasDerivAt_phiKernelDeriv p K s
  have h2 := ((hasDerivAt_dotProduct_const p.vecB (hasDerivAt_phiKernel p K s)).const_mul
    (1 / p.D)).smul_const p.vecC
  exact h1.add h2

/-- Uniform Cauchy–Schwarz squared bound `(v ⬝ᵥ X)^2 ≤ (v ⬝ᵥ v) * (X ⬝ᵥ X)` on `Fin 2`. -/
theorem sq_dotProduct_le (v X : Fin 2 → ℝ) :
    (v ⬝ᵥ X) ^ 2 ≤ (v ⬝ᵥ v) * (X ⬝ᵥ X) := by
  simp only [dotProduct, Fin.sum_univ_two]
  nlinarith [sq_nonneg (v 0 * X 1 - v 1 * X 0)]

/-- Uniform compact bounds for the forward and inverse backstepping kernels and `phi`/`varphi`
vectors on `[-lbar, 0]` and `[0, lbar] × [0, lbar]`. -/
theorem exists_kernel_bounds (p : AxonParameters) (K : Fin 2 → ℝ) {lbar : ℝ} (hlbar : 0 ≤ lbar) :
    ∃ Ck Ckx Cphi Cphip Cq Cqx Cphi_inv Cphi_invp : ℝ,
      0 < Ck ∧ 0 < Ckx ∧ 0 < Cphi ∧ 0 < Cphip ∧
      0 < Cq ∧ 0 < Cqx ∧ 0 < Cphi_inv ∧ 0 < Cphi_invp ∧
      (∀ x ∈ Icc 0 lbar, ∀ y ∈ Icc 0 lbar, |backsteppingKernel p K x y| ≤ Ck) ∧
      (∀ x ∈ Icc 0 lbar, ∀ y ∈ Icc 0 lbar, |backsteppingKernelX p K x y| ≤ Ckx) ∧
      (∀ s ∈ Icc (-lbar) 0, phiKernel p K s ⬝ᵥ phiKernel p K s ≤ Cphi) ∧
      (∀ s ∈ Icc (-lbar) 0, phiKernelDeriv p K s ⬝ᵥ phiKernelDeriv p K s ≤ Cphip) ∧
      (∀ x ∈ Icc 0 lbar, ∀ y ∈ Icc 0 lbar, |invBacksteppingKernel p K x y| ≤ Cq) ∧
      (∀ x ∈ Icc 0 lbar, ∀ y ∈ Icc 0 lbar, |invBacksteppingKernelX p K x y| ≤ Cqx) ∧
      (∀ s ∈ Icc (-lbar) 0, invPhiKernel p K s ⬝ᵥ invPhiKernel p K s ≤ Cphi_inv) ∧
      (∀ s ∈ Icc (-lbar) 0, invPhiKernelDeriv p K s ⬝ᵥ invPhiKernelDeriv p K s ≤ Cphi_invp) := by
  have hS : IsCompact (Icc (0 : ℝ) lbar ×ˢ Icc (0 : ℝ) lbar) := isCompact_Icc.prod isCompact_Icc
  have hI : IsCompact (Icc (-lbar) 0) := isCompact_Icc
  obtain ⟨Mk, hMk⟩ := hS.exists_bound_of_continuousOn
    (continuous_backsteppingKernel p K).continuousOn
  obtain ⟨Mkx, hMkx⟩ := hS.exists_bound_of_continuousOn
    (continuous_backsteppingKernelX p K).continuousOn
  obtain ⟨Mphi, hMphi⟩ := hI.exists_bound_of_continuousOn
    ((continuous_phiKernel p K).dotProduct (continuous_phiKernel p K)).continuousOn
  obtain ⟨Mphip, hMphip⟩ := hI.exists_bound_of_continuousOn
    ((continuous_phiKernelDeriv p K).dotProduct (continuous_phiKernelDeriv p K)).continuousOn
  obtain ⟨Mq, hMq⟩ := hS.exists_bound_of_continuousOn
    (continuous_invBacksteppingKernel p K).continuousOn
  obtain ⟨Mqx, hMqx⟩ := hS.exists_bound_of_continuousOn
    (continuous_invBacksteppingKernelX p K).continuousOn
  obtain ⟨Mpi, hMpi⟩ := hI.exists_bound_of_continuousOn
    ((continuous_invPhiKernel p K).dotProduct (continuous_invPhiKernel p K)).continuousOn
  obtain ⟨Mpip, hMpip⟩ := hI.exists_bound_of_continuousOn
    ((continuous_invPhiKernelDeriv p K).dotProduct (continuous_invPhiKernelDeriv p K)).continuousOn
  have h0S : (0, 0) ∈ Icc (0 : ℝ) lbar ×ˢ Icc (0 : ℝ) lbar := ⟨⟨le_rfl, hlbar⟩, ⟨le_rfl, hlbar⟩⟩
  have h0I : (0 : ℝ) ∈ Icc (-lbar) 0 := ⟨neg_nonpos.mpr hlbar, le_rfl⟩
  have hMk0 : 0 ≤ Mk := (norm_nonneg _).trans (hMk _ h0S)
  have hMkx0 : 0 ≤ Mkx := (norm_nonneg _).trans (hMkx _ h0S)
  have hMphi0 : 0 ≤ Mphi := (norm_nonneg _).trans (hMphi _ h0I)
  have hMphip0 : 0 ≤ Mphip := (norm_nonneg _).trans (hMphip _ h0I)
  have hMq0 : 0 ≤ Mq := (norm_nonneg _).trans (hMq _ h0S)
  have hMqx0 : 0 ≤ Mqx := (norm_nonneg _).trans (hMqx _ h0S)
  have hMpi0 : 0 ≤ Mpi := (norm_nonneg _).trans (hMpi _ h0I)
  have hMpip0 : 0 ≤ Mpip := (norm_nonneg _).trans (hMpip _ h0I)
  refine ⟨Mk + 1, Mkx + 1, Mphi + 1, Mphip + 1, Mq + 1, Mqx + 1, Mpi + 1, Mpip + 1,
    by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith,
    fun x hx y hy ↦ by
      simpa [Real.norm_eq_abs] using (hMk (x, y) ⟨hx, hy⟩).trans (by linarith),
    fun x hx y hy ↦ by
      simpa [Real.norm_eq_abs] using (hMkx (x, y) ⟨hx, hy⟩).trans (by linarith),
    fun s hs ↦ by
      have h := (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ hMphi s hs)
      linarith,
    fun s hs ↦ by
      have h := (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ hMphip s hs)
      linarith,
    fun x hx y hy ↦ by
      simpa [Real.norm_eq_abs] using (hMq (x, y) ⟨hx, hy⟩).trans (by linarith),
    fun x hx y hy ↦ by
      simpa [Real.norm_eq_abs] using (hMqx (x, y) ⟨hx, hy⟩).trans (by linarith),
    fun s hs ↦ by
      have h := (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ hMpi s hs)
      linarith,
    fun s hs ↦ by
      have h := (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ hMpip s hs)
      linarith⟩

/-- Uniform quadratic bounds for the nonlinear target-PDE forcing
`F(x, X) = targetForcingVec (x - l) ⬝ᵥ X` and `F_x(x, X) = targetForcingVecDeriv (x - l) ⬝ᵥ X`
on `[0, l]` whenever `0 ≤ l ≤ lbar` (Section 4.3, line 680). -/
theorem exists_targetForcing_bounds (p : AxonParameters) (K : Fin 2 → ℝ) {lbar : ℝ}
    (hlbar : 0 ≤ lbar) :
    ∃ L1 L2 L3 : ℝ, 0 < L1 ∧ 0 < L2 ∧ 0 < L3 ∧
      ∀ {l : ℝ}, 0 ≤ l → l ≤ lbar → ∀ X : Fin 2 → ℝ,
        (targetForcingVec p K (0 - l) ⬝ᵥ X) ^ 2 ≤ L1 * (X ⬝ᵥ X) ∧
        (targetForcingVec p K (l - l) ⬝ᵥ X) ^ 2 ≤ L1 * (X ⬝ᵥ X) ∧
        (∫ x in (0 : ℝ)..l, (targetForcingVecDeriv p K (x - l) ⬝ᵥ X) ^ 2) ≤ L2 * (X ⬝ᵥ X) ∧
        (∫ x in (0 : ℝ)..l, (targetForcingVec p K (x - l) ⬝ᵥ X) ^ 2) ≤ L3 * (X ⬝ᵥ X) := by
  have hF_cont : Continuous fun s ↦ targetForcingVec p K s ⬝ᵥ targetForcingVec p K s := by
    have h1 : Continuous (targetForcingVec p K) :=
      (continuous_phiKernelDeriv p K).add
        ((continuous_const.mul ((continuous_phiKernel p K).dotProduct continuous_const)).smul
          continuous_const)
    exact h1.dotProduct h1
  have hFx_cont :
      Continuous fun s ↦ targetForcingVecDeriv p K s ⬝ᵥ targetForcingVecDeriv p K s := by
    have h1 : Continuous (targetForcingVecDeriv p K) :=
      (continuous_phiKernelSecondDeriv p K).add
        ((continuous_const.mul ((continuous_phiKernelDeriv p K).dotProduct continuous_const)).smul
          continuous_const)
    exact h1.dotProduct h1
  have hI : IsCompact (Icc (-lbar) 0) := isCompact_Icc
  obtain ⟨MF, hMF⟩ := hI.exists_bound_of_continuousOn hF_cont.continuousOn
  obtain ⟨MFx, hMFx⟩ := hI.exists_bound_of_continuousOn hFx_cont.continuousOn
  have h0I : (0 : ℝ) ∈ Icc (-lbar) 0 := ⟨neg_nonpos.mpr hlbar, le_rfl⟩
  have hMF0 : 0 ≤ MF := (norm_nonneg _).trans (hMF 0 h0I)
  have hMFx0 : 0 ≤ MFx := (norm_nonneg _).trans (hMFx 0 h0I)
  let L1 : ℝ := MF + 1
  let L2 : ℝ := lbar * (MFx + 1) + 1
  let L3 : ℝ := lbar * L1 + 1
  have hL1 : 0 < L1 := by dsimp [L1]; linarith
  have hL2 : 0 < L2 := by dsimp [L2]; positivity
  have hL3 : 0 < L3 := by dsimp [L3]; positivity
  refine ⟨L1, L2, L3, hL1, hL2, hL3, fun {l} hl0 hlbar_le X ↦ ?_⟩
  have hbd_F : ∀ x ∈ Icc 0 l, (targetForcingVec p K (x - l) ⬝ᵥ X) ^ 2 ≤ L1 * (X ⬝ᵥ X) := by
    intro x hx
    have hs : x - l ∈ Icc (-lbar) 0 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hnorm := (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ hMF (x - l) hs)
    have hsq := sq_dotProduct_le (targetForcingVec p K (x - l)) X
    have hX0 : 0 ≤ X ⬝ᵥ X := Matrix.dotProduct_self_nonneg X
    exact hsq.trans (mul_le_mul_of_nonneg_right (by dsimp [L1]; linarith) hX0)
  have hbd_Fx : ∀ x ∈ Icc 0 l,
      (targetForcingVecDeriv p K (x - l) ⬝ᵥ X) ^ 2 ≤ (MFx + 1) * (X ⬝ᵥ X) := by
    intro x hx
    have hs : x - l ∈ Icc (-lbar) 0 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hnorm := (le_abs_self _).trans ((Real.norm_eq_abs _).symm ▸ hMFx (x - l) hs)
    have hsq := sq_dotProduct_le (targetForcingVecDeriv p K (x - l)) X
    have hX0 : 0 ≤ X ⬝ᵥ X := Matrix.dotProduct_self_nonneg X
    exact hsq.trans (mul_le_mul_of_nonneg_right (by linarith) hX0)
  refine ⟨hbd_F 0 ⟨le_rfl, hl0⟩, hbd_F l ⟨hl0, le_rfl⟩, ?_, ?_⟩
  · have hint_Fx : IntervalIntegrable
        (fun x ↦ (targetForcingVecDeriv p K (x - l) ⬝ᵥ X) ^ 2) volume 0 l := by
      have hc : Continuous fun x ↦ (targetForcingVecDeriv p K (x - l) ⬝ᵥ X) ^ 2 := by
        have h1 : Continuous (targetForcingVecDeriv p K) :=
          (continuous_phiKernelSecondDeriv p K).add
            ((continuous_const.mul
              ((continuous_phiKernelDeriv p K).dotProduct continuous_const)).smul continuous_const)
        exact ((h1.comp (continuous_id.sub continuous_const)).dotProduct continuous_const).pow 2
      exact hc.intervalIntegrable 0 l
    have hm := intervalIntegral.integral_mono_on hl0 hint_Fx intervalIntegrable_const hbd_Fx
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
    have hX0 : 0 ≤ X ⬝ᵥ X := Matrix.dotProduct_self_nonneg X
    calc ∫ x in (0 : ℝ)..l, (targetForcingVecDeriv p K (x - l) ⬝ᵥ X) ^ 2
        ≤ l * ((MFx + 1) * (X ⬝ᵥ X)) := hm
      _ ≤ lbar * ((MFx + 1) * (X ⬝ᵥ X)) := mul_le_mul_of_nonneg_right hlbar_le (by positivity)
      _ ≤ L2 * (X ⬝ᵥ X) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by dsimp [L2]; linarith) hX0
  · have hint_F : IntervalIntegrable
        (fun x ↦ (targetForcingVec p K (x - l) ⬝ᵥ X) ^ 2) volume 0 l := by
      have hc : Continuous fun x ↦ (targetForcingVec p K (x - l) ⬝ᵥ X) ^ 2 := by
        have h1 : Continuous (targetForcingVec p K) :=
          (continuous_phiKernelDeriv p K).add
            ((continuous_const.mul
              ((continuous_phiKernel p K).dotProduct continuous_const)).smul continuous_const)
        exact ((h1.comp (continuous_id.sub continuous_const)).dotProduct continuous_const).pow 2
      exact hc.intervalIntegrable 0 l
    have hm := intervalIntegral.integral_mono_on hl0 hint_F intervalIntegrable_const hbd_F
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hm
    have hX0 : 0 ≤ X ⬝ᵥ X := Matrix.dotProduct_self_nonneg X
    calc ∫ x in (0 : ℝ)..l, (targetForcingVec p K (x - l) ⬝ᵥ X) ^ 2
        ≤ l * (L1 * (X ⬝ᵥ X)) := hm
      _ ≤ lbar * (L1 * (X ⬝ᵥ X)) := mul_le_mul_of_nonneg_right hlbar_le (by positivity)
      _ ≤ L3 * (X ⬝ᵥ X) := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (by dsimp [L3]; linarith) hX0

end KernelBounds

end Papers.arxiv_2109_14095

end
