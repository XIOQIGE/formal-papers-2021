module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Du, M. Monir Uddin, A. Mostakim Fony,
   Md. Tanzim Hossain, Mohammaed Sahadat-Hossain, "Frequency Limited $\mathcal{H}_2$ Optimal
   Model Reduction of Large-Scale Sparse Dynamical Systems", arXiv:2101.04566 (v1),
   https://arxiv.org/abs/2101.04566. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2101_04566.Defs

/-!
# Wilson First-Order $\mathcal{H}_2$ Optimality Conditions and Oblique Projections

This module formalizes the first-order perturbation derivation of the Wilson $\mathcal{H}_2$
optimality conditions, real and Hermitian stationarity predicates, directional-derivative
characterizations, and oblique projection factorizations for Xin Du, M. Monir Uddin, A. Mostakim
Fony, Md. Tanzim Hossain, and Mohammaed Sahadat-Hossain, *Frequency Limited $\mathcal{H}_2$ Optimal
Model Reduction of Large-Scale Sparse Dynamical Systems* (`arXiv:2101.04566v1`):

1. **Wilson gradients and stationarity (`wilsonGradA`, `wilsonGradB`, `wilsonGradC`,
   `IsWilsonStationary`, `IsHermitianWilsonStationary`)**: explicit gradient matrices, exact
   tangent variation `h2ErrorSq_directional_variation`, pathwise derivative `hasDerivAt_h2ErrorSq`,
   and equivalence with vanishing directional derivatives
   (`wilsonGrad_eq_zero_iff_isWilsonStationary`, `isWilsonStationary_iff_forall_directional_zero`).
2. **Oblique projection recovery (`wilsonRightProj`, `wilsonLeftProj`, `wilsonLeftProjHerm`)**:
   real and Hermitian $E$-biorthogonality, projector idempotence, and exact recovery of
   $\hat B = W^\mathsf{T} B$, $\hat C = C V$, and $\hat A = W^\mathsf{T} A V$ via both primal
   controllability and dual observability equations.

## Main declarations

* `Papers.arxiv_2101_04566.wilsonGradA`, `Papers.arxiv_2101_04566.wilsonGradB`,
  `Papers.arxiv_2101_04566.wilsonGradC`, `Papers.arxiv_2101_04566.IsWilsonStationary`,
  `Papers.arxiv_2101_04566.IsHermitianWilsonStationary`,
  `Papers.arxiv_2101_04566.h2ErrorSq_directional_variation`,
  `Papers.arxiv_2101_04566.hasDerivAt_h2ErrorSq`,
  `Papers.arxiv_2101_04566.wilsonGrad_eq_zero_iff_isWilsonStationary`,
  `Papers.arxiv_2101_04566.isWilsonStationary_iff_forall_directional_zero`.
* `Papers.arxiv_2101_04566.wilsonRightProj`, `Papers.arxiv_2101_04566.wilsonLeftProj`,
  `Papers.arxiv_2101_04566.wilson_biorthogonal`,
  `Papers.arxiv_2101_04566.wilson_obliqueProj_idem`,
  `Papers.arxiv_2101_04566.wilson_Bhat_eq`, `Papers.arxiv_2101_04566.wilson_Chat_eq`,
  `Papers.arxiv_2101_04566.wilson_Ahat_eq`, `Papers.arxiv_2101_04566.wilson_Ahat_eq_dual`,
  `Papers.arxiv_2101_04566.wilsonLeftProjHerm`,
  `Papers.arxiv_2101_04566.wilsonHerm_biorthogonal`,
  `Papers.arxiv_2101_04566.wilsonHerm_obliqueProj_idem`,
  `Papers.arxiv_2101_04566.wilsonHerm_Bhat_eq`, `Papers.arxiv_2101_04566.wilsonHerm_Chat_eq`,
  `Papers.arxiv_2101_04566.wilsonHerm_Ahat_eq`.

## Source correspondence

All references are to `main1.tex` (`arXiv:2101.04566v1`):
* Section 2, \eqref{eq:gensys:eerrex} and
  \eqref{eq:gensys:wilsoncondition1}--\eqref{eq:gensys:reducedmatrices}:
  `wilsonGradA`, `wilsonGradB`, `wilsonGradC`, `IsWilsonStationary`,
  `h2ErrorSq_directional_variation`, `hasDerivAt_h2ErrorSq`,
  `wilsonGrad_eq_zero_iff_isWilsonStationary`, `isWilsonStationary_iff_forall_directional_zero`,
  `wilsonRightProj`, `wilsonLeftProj`, `wilson_biorthogonal`, `wilson_obliqueProj_idem`,
  `wilson_Bhat_eq`, `wilson_Chat_eq`, `wilson_Ahat_eq`, `wilson_Ahat_eq_dual`.
* Section 3, \eqref{eq:flmor:splitedlyap1}--\eqref{eq:flmor:splitedlyap6} and
  ``:
  `IsHermitianWilsonStationary`, `wilsonLeftProjHerm`, `wilsonHerm_biorthogonal`,
  `wilsonHerm_obliqueProj_idem`, `wilsonHerm_Bhat_eq`, `wilsonHerm_Chat_eq`,
  `wilsonHerm_Ahat_eq`.

## Formalization Notes

Repairs the $E^{-1}$ scaling mismatch between
\eqref{eq:gensys:wilsoncondition1}--\eqref{eq:gensys:wilsoncondition3} and
\eqref{eq:gensys:reducedmatrices}, and the cross-term sign $-2\,\mathrm{tr}(C M \hat C^\mathsf{T})$
in \eqref{eq:gensys:eerrex} (see `README.md#formalization-notes`).
-/

@[expose] public section

namespace Papers.arxiv_2101_04566

open Matrix
open scoped Matrix

/-! ### 1. Wilson Gradients, Directional Derivative, and Stationarity Conditions -/

section WilsonGradients

variable {n r p m R : Type*} [Fintype n] [Fintype r] [CommRing R]

/-- Wilson gradient matrix with respect to $\hat A$:
$\nabla_{\hat A} \Xi^2 = 2 (\hat Q \hat P + N^\mathsf{T} E M)$. -/
def wilsonGradA (E : Matrix n n R) (Phat Qhat : Matrix r r R) (M N : Matrix n r R) :
    Matrix r r R := (2 : R) • (Qhat * Phat + Nᵀ * E * M)

/-- Definitional expansion of `wilsonGradA`. -/
theorem wilsonGradA_def (E : Matrix n n R) (Phat Qhat : Matrix r r R) (M N : Matrix n r R) :
    wilsonGradA E Phat Qhat M N = (2 : R) • (Qhat * Phat + Nᵀ * E * M) := rfl

@[simp, grind =] theorem wilsonGradA_apply (E : Matrix n n R) (Phat Qhat : Matrix r r R)
    (M N : Matrix n r R) (i j : r) :
    wilsonGradA E Phat Qhat M N i j = (2 : R) * ((Qhat * Phat) i j + (Nᵀ * E * M) i j) := by
  simp [wilsonGradA_def, smul_eq_mul]

/-- Wilson gradient matrix with respect to $\hat B$ for generalized state-space error systems:
$\nabla_{\hat B} \Xi^2 = 2 (\hat Q \hat B + N^\mathsf{T} B)$. -/
def wilsonGradB (B : Matrix n p R) (Bhat : Matrix r p R) (Qhat : Matrix r r R)
    (N : Matrix n r R) : Matrix r p R := (2 : R) • (Qhat * Bhat + Nᵀ * B)

/-- Definitional expansion of `wilsonGradB`. -/
theorem wilsonGradB_def (B : Matrix n p R) (Bhat : Matrix r p R) (Qhat : Matrix r r R)
    (N : Matrix n r R) : wilsonGradB B Bhat Qhat N = (2 : R) • (Qhat * Bhat + Nᵀ * B) := rfl

@[simp, grind =] theorem wilsonGradB_apply (B : Matrix n p R) (Bhat : Matrix r p R)
    (Qhat : Matrix r r R) (N : Matrix n r R) (i : r) (j : p) :
    wilsonGradB B Bhat Qhat N i j = (2 : R) * ((Qhat * Bhat) i j + (Nᵀ * B) i j) := by
  simp [wilsonGradB_def, smul_eq_mul]

/-- Wilson gradient matrix with respect to $\hat C$:
$\nabla_{\hat C} \Xi^2 = 2 (\hat C \hat P - C M)$. -/
def wilsonGradC (C : Matrix m n R) (Chat : Matrix m r R) (Phat : Matrix r r R)
    (M : Matrix n r R) : Matrix m r R := (2 : R) • (Chat * Phat - C * M)

/-- Definitional expansion of `wilsonGradC`. -/
theorem wilsonGradC_def (C : Matrix m n R) (Chat : Matrix m r R) (Phat : Matrix r r R)
    (M : Matrix n r R) : wilsonGradC C Chat Phat M = (2 : R) • (Chat * Phat - C * M) := rfl

@[simp, grind =] theorem wilsonGradC_apply (C : Matrix m n R) (Chat : Matrix m r R)
    (Phat : Matrix r r R) (M : Matrix n r R) (i : m) (j : r) :
    wilsonGradC C Chat Phat M i j = (2 : R) * ((Chat * Phat) i j - (C * M) i j) := by
  simp [wilsonGradC_def, smul_eq_mul]

/-- **Wilson first-order $\mathcal{H}_2$ stationarity conditions** for `sys = (E, A, B, C, D)`,
reduced input/output matrices `(Bhat, Chat)`, reduced Gramians `(Phat, Qhat)`, and Sylvester
cross-Gramians `(M, N)`:
$\hat Q \hat P + N^\mathsf{T} E M = 0$, $\hat Q \hat B + N^\mathsf{T} B = 0$, and
$\hat C \hat P - C M = 0$. -/
def IsWilsonStationary (sys : DescriptorRealization n p m R) (Bhat : Matrix r p R)
    (Chat : Matrix m r R) (Phat Qhat : Matrix r r R) (M N : Matrix n r R) : Prop :=
  Qhat * Phat + Nᵀ * sys.E * M = 0 ∧ Qhat * Bhat + Nᵀ * sys.B = 0 ∧ Chat * Phat - sys.C * M = 0

/-- Definitional expansion of `IsWilsonStationary`. -/
theorem isWilsonStationary_def (sys : DescriptorRealization n p m R) (Bhat : Matrix r p R)
    (Chat : Matrix m r R) (Phat Qhat : Matrix r r R) (M N : Matrix n r R) :
    IsWilsonStationary sys Bhat Chat Phat Qhat M N =
      (Qhat * Phat + Nᵀ * sys.E * M = 0 ∧ Qhat * Bhat + Nᵀ * sys.B = 0 ∧
        Chat * Phat - sys.C * M = 0) := rfl

@[simp, grind =] theorem isWilsonStationary_iff (sys : DescriptorRealization n p m R)
    (Bhat : Matrix r p R) (Chat : Matrix m r R) (Phat Qhat : Matrix r r R) (M N : Matrix n r R) :
    IsWilsonStationary sys Bhat Chat Phat Qhat M N ↔
      Qhat * Phat + Nᵀ * sys.E * M = 0 ∧ Qhat * Bhat + Nᵀ * sys.B = 0 ∧
        Chat * Phat - sys.C * M = 0 := Iff.rfl

end WilsonGradients

section WilsonStationarityHermitian

variable {n r p m R : Type*} [Fintype n] [Fintype r] [CommRing R] [StarRing R]

/-- **Hermitian Wilson first-order stationarity conditions** over a commutative star ring `R`
(such as $\mathbb{C}$ in frequency-limited $\mathcal{H}_{2,\omega}$ model reduction):
$\hat Q \hat P + N^\mathrm{H} E M = 0$, $\hat Q \hat B + N^\mathrm{H} B = 0$, and
$\hat C \hat P - C M = 0$. -/
def IsHermitianWilsonStationary (sys : DescriptorRealization n p m R)
    (Bhat : Matrix r p R) (Chat : Matrix m r R) (Phat Qhat : Matrix r r R)
    (M N : Matrix n r R) : Prop :=
  Qhat * Phat + Nᴴ * sys.E * M = 0 ∧ Qhat * Bhat + Nᴴ * sys.B = 0 ∧ Chat * Phat - sys.C * M = 0

/-- Definitional expansion of `IsHermitianWilsonStationary`. -/
theorem isHermitianWilsonStationary_def (sys : DescriptorRealization n p m R)
    (Bhat : Matrix r p R) (Chat : Matrix m r R) (Phat Qhat : Matrix r r R)
    (M N : Matrix n r R) :
    IsHermitianWilsonStationary sys Bhat Chat Phat Qhat M N =
      (Qhat * Phat + Nᴴ * sys.E * M = 0 ∧ Qhat * Bhat + Nᴴ * sys.B = 0 ∧
        Chat * Phat - sys.C * M = 0) := rfl

@[simp, grind =] theorem isHermitianWilsonStationary_iff (sys : DescriptorRealization n p m R)
    (Bhat : Matrix r p R) (Chat : Matrix m r R) (Phat Qhat : Matrix r r R)
    (M N : Matrix n r R) :
    IsHermitianWilsonStationary sys Bhat Chat Phat Qhat M N ↔
      Qhat * Phat + Nᴴ * sys.E * M = 0 ∧ Qhat * Bhat + Nᴴ * sys.B = 0 ∧
        Chat * Phat - sys.C * M = 0 := Iff.rfl

@[grind =] theorem isHermitianWilsonStationary_of_trivialStar [TrivialStar R]
    (sys : DescriptorRealization n p m R) (Bhat : Matrix r p R) (Chat : Matrix m r R)
    (Phat Qhat : Matrix r r R) (M N : Matrix n r R) :
    IsHermitianWilsonStationary sys Bhat Chat Phat Qhat M N ↔
      IsWilsonStationary sys Bhat Chat Phat Qhat M N := by simp

end WilsonStationarityHermitian

section DirectionalVariation

private lemma trace_mul_transpose_right {α β R : Type*} [Fintype α] [Fintype β] [CommRing R]
    (X Y : Matrix α β R) : (X * Yᵀ).trace = (Xᵀ * Y).trace := by
  rw [← Matrix.trace_transpose (X * Yᵀ), transpose_mul, transpose_transpose, Matrix.trace_mul_comm]

/-- **Exact first-order directional derivative identity for the squared $\mathcal{H}_2$ error**:
if $(\hat P, \hat Q)$ are symmetric, $\hat Q$ solves
$\hat A^\mathsf{T} \hat Q + \hat Q \hat A + \hat C^\mathsf{T} \hat C = 0$, $N$ solves
$A^\mathsf{T} N + E^\mathsf{T} N \hat A - C^\mathsf{T} \hat C = 0$, and tangent Gramian variations
`(dPhat, dM)` satisfy the differentiated reduced Lyapunov and controllability Sylvester equations
for tangent perturbations `(dA, dB, dC)`, then the first-order variation of
$\mathrm{tr}(C P C^\mathsf{T}) + \mathrm{tr}(\hat C \hat P \hat C^\mathsf{T}) -
2\,\mathrm{tr}(C M \hat C^\mathsf{T})$ equals the Frobenius inner product with `wilsonGradA`,
`wilsonGradB`, and `wilsonGradC`. -/
theorem h2ErrorSq_directional_variation
    {n r p m R : Type*} [Fintype n] [Fintype r] [Fintype p] [Fintype m] [CommRing R]
    {sys : DescriptorRealization n p m R}
    {Ahat : Matrix r r R} {Bhat : Matrix r p R} {Chat : Matrix m r R}
    {Phat Qhat : Matrix r r R} {M N : Matrix n r R}
    {dA dPhat : Matrix r r R} {dB : Matrix r p R} {dM : Matrix n r R} (dC : Matrix m r R)
    (hPsym : Phatᵀ = Phat) (hQsym : Qhatᵀ = Qhat)
    (hQhat : Ahatᵀ * Qhat + Qhat * Ahat + Chatᵀ * Chat = 0)
    (hN : sys.Aᵀ * N + sys.Eᵀ * N * Ahat - sys.Cᵀ * Chat = 0)
    (hdPhat : dA * Phat + Ahat * dPhat + dPhat * Ahatᵀ + Phat * dAᵀ +
      dB * Bhatᵀ + Bhat * dBᵀ = 0)
    (hdM : sys.A * dM + sys.E * dM * Ahatᵀ + sys.E * M * dAᵀ + sys.B * dBᵀ = 0) :
    ((dC * Phat * Chatᵀ + Chat * dPhat * Chatᵀ + Chat * Phat * dCᵀ) -
      (2 : R) • (sys.C * dM * Chatᵀ + sys.C * M * dCᵀ)).trace =
    ((wilsonGradA sys.E Phat Qhat M N)ᵀ * dA).trace +
      ((wilsonGradB sys.B Bhat Qhat N)ᵀ * dB).trace +
      ((wilsonGradC sys.C Chat Phat M)ᵀ * dC).trace := by
  have hCC : Chatᵀ * Chat = -(Ahatᵀ * Qhat + Qhat * Ahat) := eq_neg_of_add_eq_zero_right hQhat
  have hdP_sub : -(Ahat * dPhat + dPhat * Ahatᵀ) =
      dA * Phat + Phat * dAᵀ + dB * Bhatᵀ + Bhat * dBᵀ := by
    have hsub := congrArg (· - (Ahat * dPhat + dPhat * Ahatᵀ)) hdPhat
    have hlhs : dA * Phat + Ahat * dPhat + dPhat * Ahatᵀ + Phat * dAᵀ +
        dB * Bhatᵀ + Bhat * dBᵀ - (Ahat * dPhat + dPhat * Ahatᵀ) =
        dA * Phat + Phat * dAᵀ + dB * Bhatᵀ + Bhat * dBᵀ := by abel
    rw [hlhs, zero_sub] at hsub; exact hsub.symm
  have hQPT : (Qhat * Phat)ᵀ = Phat * Qhat := by rw [transpose_mul, hPsym, hQsym]
  have hQBT : (Qhat * Bhat)ᵀ = Bhatᵀ * Qhat := by rw [transpose_mul, hQsym]
  have hCPT : (Chat * Phat)ᵀ = Phat * Chatᵀ := by rw [transpose_mul, hPsym]
  have hCdPC : (Chat * dPhat * Chatᵀ).trace =
      2 * ((Qhat * Phat)ᵀ * dA).trace + 2 * ((Qhat * Bhat)ᵀ * dB).trace := by
    have h1 : (Chat * dPhat * Chatᵀ).trace = ((Chatᵀ * Chat) * dPhat).trace := by
      rw [Matrix.trace_mul_comm (Chat * dPhat) Chatᵀ, Matrix.mul_assoc]
    have h2 : ((Ahatᵀ * Qhat) * dPhat).trace = (Qhat * (dPhat * Ahatᵀ)).trace := by
      rw [Matrix.mul_assoc Ahatᵀ Qhat dPhat, Matrix.trace_mul_comm Ahatᵀ (Qhat * dPhat),
        Matrix.mul_assoc]
    have h3 : (Chat * dPhat * Chatᵀ).trace = (Qhat * (-(Ahat * dPhat + dPhat * Ahatᵀ))).trace := by
      rw [h1, hCC, Matrix.neg_mul, Matrix.add_mul, Matrix.trace_neg, Matrix.trace_add, h2,
        Matrix.mul_assoc Qhat Ahat dPhat, Matrix.mul_neg, Matrix.mul_add, Matrix.trace_neg,
        Matrix.trace_add]; ring
    have h4 : (Qhat * (dA * Phat)).trace = ((Qhat * Phat)ᵀ * dA).trace := by
      rw [← Matrix.mul_assoc Qhat dA Phat, Matrix.trace_mul_comm (Qhat * dA) Phat,
        ← Matrix.mul_assoc Phat Qhat dA, hQPT]
    have h5 : (Qhat * (Phat * dAᵀ)).trace = ((Qhat * Phat)ᵀ * dA).trace := by
      rw [← Matrix.mul_assoc, trace_mul_transpose_right]
    have h6 : (Qhat * (dB * Bhatᵀ)).trace = ((Qhat * Bhat)ᵀ * dB).trace := by
      rw [← Matrix.mul_assoc Qhat dB Bhatᵀ, Matrix.trace_mul_comm (Qhat * dB) Bhatᵀ,
        ← Matrix.mul_assoc Bhatᵀ Qhat dB, hQBT]
    have h7 : (Qhat * (Bhat * dBᵀ)).trace = ((Qhat * Bhat)ᵀ * dB).trace := by
      rw [← Matrix.mul_assoc, trace_mul_transpose_right]
    rw [h3, hdP_sub, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, h4, h5, h6, h7]; ring
  have hNT : Nᵀ * sys.A + Ahatᵀ * Nᵀ * sys.E - Chatᵀ * sys.C = 0 := by
    simpa only [transpose_sub, transpose_add, transpose_mul, transpose_transpose, transpose_zero,
      Matrix.mul_assoc] using congrArg Matrix.transpose hN
  have hCtC : Chatᵀ * sys.C = Nᵀ * sys.A + Ahatᵀ * Nᵀ * sys.E := (sub_eq_zero.mp hNT).symm
  have hdM_sub : sys.A * dM + sys.E * dM * Ahatᵀ = -(sys.E * M * dAᵀ + sys.B * dBᵀ) :=
    eq_neg_of_add_eq_zero_left (by simpa only [add_assoc] using hdM)
  have hCdMC : (sys.C * dM * Chatᵀ).trace =
      -(((Nᵀ * sys.E * M)ᵀ * dA).trace + ((Nᵀ * sys.B)ᵀ * dB).trace) := by
    have h1 : (sys.C * dM * Chatᵀ).trace = ((Chatᵀ * sys.C) * dM).trace := by
      rw [Matrix.trace_mul_comm (sys.C * dM) Chatᵀ, Matrix.mul_assoc]
    have h2 : ((Ahatᵀ * Nᵀ * sys.E) * dM).trace = (Nᵀ * (sys.E * dM * Ahatᵀ)).trace := by
      rw [Matrix.mul_assoc Ahatᵀ Nᵀ sys.E, Matrix.mul_assoc Ahatᵀ (Nᵀ * sys.E) dM,
        Matrix.trace_mul_comm Ahatᵀ (Nᵀ * sys.E * dM)]
      simp only [Matrix.mul_assoc]
    have h3 : (sys.C * dM * Chatᵀ).trace = (Nᵀ * (sys.A * dM + sys.E * dM * Ahatᵀ)).trace := by
      rw [h1, hCtC, Matrix.add_mul, Matrix.trace_add, Matrix.mul_assoc Nᵀ sys.A dM, h2,
        Matrix.mul_add, Matrix.trace_add]
    have h4 : (Nᵀ * (sys.E * M * dAᵀ)).trace = ((Nᵀ * sys.E * M)ᵀ * dA).trace := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_transpose_right]
    have h5 : (Nᵀ * (sys.B * dBᵀ)).trace = ((Nᵀ * sys.B)ᵀ * dB).trace := by
      rw [← Matrix.mul_assoc, trace_mul_transpose_right]
    rw [h3, hdM_sub, Matrix.mul_neg, Matrix.mul_add, Matrix.trace_neg, Matrix.trace_add, h4, h5]
  have hdCPC : (dC * Phat * Chatᵀ).trace = ((Chat * Phat)ᵀ * dC).trace := by
    rw [Matrix.mul_assoc dC Phat Chatᵀ, Matrix.trace_mul_comm dC (Phat * Chatᵀ), hCPT]
  have hGA : ((wilsonGradA sys.E Phat Qhat M N)ᵀ * dA).trace =
      2 * (((Qhat * Phat)ᵀ * dA).trace + ((Nᵀ * sys.E * M)ᵀ * dA).trace) := by
    rw [wilsonGradA_def, transpose_smul, transpose_add, Matrix.smul_mul, Matrix.add_mul,
      Matrix.trace_smul, Matrix.trace_add, smul_eq_mul]
  have hGB : ((wilsonGradB sys.B Bhat Qhat N)ᵀ * dB).trace =
      2 * (((Qhat * Bhat)ᵀ * dB).trace + ((Nᵀ * sys.B)ᵀ * dB).trace) := by
    rw [wilsonGradB_def, transpose_smul, transpose_add, Matrix.smul_mul, Matrix.add_mul,
      Matrix.trace_smul, Matrix.trace_add, smul_eq_mul]
  have hGC : ((wilsonGradC sys.C Chat Phat M)ᵀ * dC).trace =
      2 * (((Chat * Phat)ᵀ * dC).trace - ((sys.C * M)ᵀ * dC).trace) := by
    rw [wilsonGradC_def, transpose_smul, transpose_sub, Matrix.smul_mul, Matrix.sub_mul,
      Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul]
  rw [Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_add,
    smul_eq_mul, hdCPC, hCdPC, trace_mul_transpose_right (Chat * Phat) dC, hCdMC,
    trace_mul_transpose_right (sys.C * M) dC, hGA, hGB, hGC]
  ring

private lemma hasDerivAt_matrix_mul_apply {α β γ : Type*} [Fintype β]
    {X : ℝ → Matrix α β ℝ} {Y : ℝ → Matrix β γ ℝ} {dX : Matrix α β ℝ} {dY : Matrix β γ ℝ} {t₀ : ℝ}
    (hX : ∀ i k, HasDerivAt (fun t ↦ X t i k) (dX i k) t₀)
    (hY : ∀ k j, HasDerivAt (fun t ↦ Y t k j) (dY k j) t₀) (i : α) (j : γ) :
    HasDerivAt (fun t ↦ (X t * Y t) i j) ((dX * Y t₀ + X t₀ * dY) i j) t₀ := by
  have hsum := HasDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦ (hX i k).mul (hY k j)
  have hf : (∑ k : β, ((fun t ↦ X t i k) * fun t ↦ Y t k j)) = fun t ↦ (X t * Y t) i j := by
    ext t; simp [Matrix.mul_apply]
  have hd : (∑ k : β, (dX i k * Y t₀ k j + X t₀ i k * dY k j)) =
      (dX * Y t₀ + X t₀ * dY) i j := by simp [Matrix.mul_apply, Finset.sum_add_distrib]
  rwa [hf, hd] at hsum

private lemma hasDerivAt_const_matrix_mul_apply {α β γ : Type*} [Fintype β]
    (A : Matrix α β ℝ) {Y : ℝ → Matrix β γ ℝ} {dY : Matrix β γ ℝ} {t₀ : ℝ}
    (hY : ∀ k j, HasDerivAt (fun t ↦ Y t k j) (dY k j) t₀) (i : α) (j : γ) :
    HasDerivAt (fun t ↦ (A * Y t) i j) ((A * dY) i j) t₀ := by
  have hsum := HasDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦ (hY k j).const_mul (A i k)
  have hf : (∑ k : β, fun t ↦ A i k * Y t k j) = fun t ↦ (A * Y t) i j := by
    ext t; simp [Matrix.mul_apply]
  have hd : (∑ k : β, A i k * dY k j) = (A * dY) i j := by simp [Matrix.mul_apply]
  rwa [hf, hd] at hsum

/-- **Pathwise real derivative of the squared $\mathcal{H}_2$ error along a smooth reduced-model
curve**: along any entrywise differentiable family `t ↦ (Ahat t, Bhat t, Chat t, Phat t, M t)`
satisfying `Ahat t * Phat t + Phat t * (Ahat t)ᵀ + Bhat t * (Bhat t)ᵀ = 0` and
`sys.A * M t + sys.E * M t * (Ahat t)ᵀ + sys.B * (Bhat t)ᵀ = 0` for all `t`, together with the
observability equations and Gramian symmetry at `t₀`, the scalar error curve has derivative at
`t₀` equal to the Frobenius inner product with the Wilson gradients. -/
theorem hasDerivAt_h2ErrorSq
    {n r p m : Type*} [Fintype n] [Fintype r] [Fintype p] [Fintype m]
    (sys : DescriptorRealization n p m ℝ) (P : Matrix n n ℝ)
    {Ahat : ℝ → Matrix r r ℝ} {Bhat : ℝ → Matrix r p ℝ} {Chat : ℝ → Matrix m r ℝ}
    {Phat : ℝ → Matrix r r ℝ} {M : ℝ → Matrix n r ℝ}
    {dA dPhat Qhat : Matrix r r ℝ} {dB : Matrix r p ℝ} {dC : Matrix m r ℝ}
    {dM N : Matrix n r ℝ} {t₀ : ℝ}
    (hdA : ∀ i j, HasDerivAt (fun t ↦ Ahat t i j) (dA i j) t₀)
    (hdB : ∀ i j, HasDerivAt (fun t ↦ Bhat t i j) (dB i j) t₀)
    (hdC : ∀ i j, HasDerivAt (fun t ↦ Chat t i j) (dC i j) t₀)
    (hdP : ∀ i j, HasDerivAt (fun t ↦ Phat t i j) (dPhat i j) t₀)
    (hdM : ∀ i j, HasDerivAt (fun t ↦ M t i j) (dM i j) t₀)
    (hPsym : (Phat t₀)ᵀ = Phat t₀) (hQsym : Qhatᵀ = Qhat)
    (hPhat : ∀ t, Ahat t * Phat t + Phat t * (Ahat t)ᵀ + Bhat t * (Bhat t)ᵀ = 0)
    (hM : ∀ t, sys.A * M t + sys.E * M t * (Ahat t)ᵀ + sys.B * (Bhat t)ᵀ = 0)
    (hQhat : (Ahat t₀)ᵀ * Qhat + Qhat * Ahat t₀ + (Chat t₀)ᵀ * Chat t₀ = 0)
    (hN : sys.Aᵀ * N + sys.Eᵀ * N * Ahat t₀ - sys.Cᵀ * Chat t₀ = 0) :
    HasDerivAt
      (fun t ↦ (sys.C * P * sys.Cᵀ).trace + (Chat t * Phat t * (Chat t)ᵀ).trace -
        2 * (sys.C * M t * (Chat t)ᵀ).trace)
      (((wilsonGradA sys.E (Phat t₀) Qhat (M t₀) N)ᵀ * dA).trace +
        ((wilsonGradB sys.B (Bhat t₀) Qhat N)ᵀ * dB).trace +
        ((wilsonGradC sys.C (Chat t₀) (Phat t₀) (M t₀))ᵀ * dC).trace) t₀ := by
  have hdAT : ∀ i j, HasDerivAt (fun t ↦ (Ahat t)ᵀ i j) (dAᵀ i j) t₀ := fun i j ↦ hdA j i
  have hdBT : ∀ i j, HasDerivAt (fun t ↦ (Bhat t)ᵀ i j) (dBᵀ i j) t₀ := fun i j ↦ hdB j i
  have hdCT : ∀ i j, HasDerivAt (fun t ↦ (Chat t)ᵀ i j) (dCᵀ i j) t₀ := fun i j ↦ hdC j i
  have hdPhat_eq : dA * Phat t₀ + Ahat t₀ * dPhat + dPhat * (Ahat t₀)ᵀ +
      Phat t₀ * dAᵀ + dB * (Bhat t₀)ᵀ + Bhat t₀ * dBᵀ = 0 := by
    ext i j
    have hsum := ((hasDerivAt_matrix_mul_apply hdA hdP i j).add
      (hasDerivAt_matrix_mul_apply hdP hdAT i j)).add (hasDerivAt_matrix_mul_apply hdB hdBT i j)
    have hf : (((fun t ↦ (Ahat t * Phat t) i j) + fun t ↦ (Phat t * (Ahat t)ᵀ) i j) +
        fun t ↦ (Bhat t * (Bhat t)ᵀ) i j) = fun _ ↦ (0 : ℝ) := by
      ext t; change (Ahat t * Phat t + Phat t * (Ahat t)ᵀ + Bhat t * (Bhat t)ᵀ) i j = 0
      rw [hPhat t, Matrix.zero_apply]
    rw [hf] at hsum
    simpa only [Matrix.add_apply, Matrix.zero_apply, add_assoc] using
      hsum.unique (hasDerivAt_const t₀ 0)
  have hdM_eq : sys.A * dM + sys.E * dM * (Ahat t₀)ᵀ +
      sys.E * M t₀ * dAᵀ + sys.B * dBᵀ = 0 := by
    ext i j
    have hEM := hasDerivAt_const_matrix_mul_apply sys.E hdM
    have hsum := ((hasDerivAt_const_matrix_mul_apply sys.A hdM i j).add
      (hasDerivAt_matrix_mul_apply hEM hdAT i j)).add
      (hasDerivAt_const_matrix_mul_apply sys.B hdBT i j)
    have hf : (((fun t ↦ (sys.A * M t) i j) + fun t ↦ (sys.E * M t * (Ahat t)ᵀ) i j) +
        fun t ↦ (sys.B * (Bhat t)ᵀ) i j) = fun _ ↦ (0 : ℝ) := by
      ext t; change (sys.A * M t + sys.E * M t * (Ahat t)ᵀ + sys.B * (Bhat t)ᵀ) i j = 0
      rw [hM t, Matrix.zero_apply]
    rw [hf] at hsum
    simpa only [Matrix.add_apply, Matrix.zero_apply, add_assoc] using
      hsum.unique (hasDerivAt_const t₀ 0)
  have hCPC_entry := hasDerivAt_matrix_mul_apply (hasDerivAt_matrix_mul_apply hdC hdP) hdCT
  have hCPC_tr : HasDerivAt (fun t ↦ (Chat t * Phat t * (Chat t)ᵀ).trace)
      ((dC * Phat t₀ * (Chat t₀)ᵀ + Chat t₀ * dPhat * (Chat t₀)ᵀ +
        Chat t₀ * Phat t₀ * dCᵀ).trace) t₀ := by
    have htr := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hCPC_entry i i
    have hf : (∑ i : m, fun t ↦ (Chat t * Phat t * (Chat t)ᵀ) i i) =
        fun t ↦ (Chat t * Phat t * (Chat t)ᵀ).trace := by ext t; simp [Matrix.trace, Matrix.diag]
    have hd : (∑ i : m, (((dC * Phat t₀ + Chat t₀ * dPhat) * (Chat t₀)ᵀ +
        Chat t₀ * Phat t₀ * dCᵀ) i i)) =
        (dC * Phat t₀ * (Chat t₀)ᵀ + Chat t₀ * dPhat * (Chat t₀)ᵀ +
          Chat t₀ * Phat t₀ * dCᵀ).trace := by simp [Matrix.trace, Matrix.diag, Matrix.add_mul]
    rwa [hf, hd] at htr
  have hCMC_entry := hasDerivAt_matrix_mul_apply
    (hasDerivAt_const_matrix_mul_apply sys.C hdM) hdCT
  have hCMC_tr : HasDerivAt (fun t ↦ (sys.C * M t * (Chat t)ᵀ).trace)
      ((sys.C * dM * (Chat t₀)ᵀ + sys.C * M t₀ * dCᵀ).trace) t₀ := by
    have htr := HasDerivAt.sum fun i (_ : i ∈ Finset.univ) ↦ hCMC_entry i i
    have hf : (∑ i : m, fun t ↦ (sys.C * M t * (Chat t)ᵀ) i i) =
        fun t ↦ (sys.C * M t * (Chat t)ᵀ).trace := by ext t; simp [Matrix.trace, Matrix.diag]
    have hd : (∑ i : m, (sys.C * dM * (Chat t₀)ᵀ + sys.C * M t₀ * dCᵀ) i i) =
        (sys.C * dM * (Chat t₀)ᵀ + sys.C * M t₀ * dCᵀ).trace := by simp [Matrix.trace, Matrix.diag]
    rwa [hf, hd] at htr
  have htot := ((hasDerivAt_const t₀ (sys.C * P * sys.Cᵀ).trace).add hCPC_tr).sub
    (hCMC_tr.const_mul 2)
  have halg := h2ErrorSq_directional_variation dC hPsym hQsym hQhat hN hdPhat_eq hdM_eq
  have hrew : 0 + (dC * Phat t₀ * (Chat t₀)ᵀ + Chat t₀ * dPhat * (Chat t₀)ᵀ +
        Chat t₀ * Phat t₀ * dCᵀ).trace -
      2 * (sys.C * dM * (Chat t₀)ᵀ + sys.C * M t₀ * dCᵀ).trace =
      ((dC * Phat t₀ * (Chat t₀)ᵀ + Chat t₀ * dPhat * (Chat t₀)ᵀ + Chat t₀ * Phat t₀ * dCᵀ) -
        (2 : ℝ) • (sys.C * dM * (Chat t₀)ᵀ + sys.C * M t₀ * dCᵀ)).trace := by
    rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, zero_add]
  rw [hrew, halg] at htot
  exact htot

end DirectionalVariation

section StationarityCharacterization

private lemma trace_transpose_mul_single {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommRing R] (G : Matrix α β R) (i : α) (j : β) :
    (Gᵀ * Matrix.single i j (1 : R)).trace = G i j := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single, ite_and]

/-- **Gradient-vanishing characterization of `IsWilsonStationary`**: over any commutative ring
without zero divisors in which $2 \ne 0$, all three Wilson gradient matrices vanish if and only if
`IsWilsonStationary` holds. -/
theorem wilsonGrad_eq_zero_iff_isWilsonStationary
    {n r p m R : Type*} [Fintype n] [Fintype r] [CommRing R] [NoZeroDivisors R] [NeZero (2 : R)]
    (sys : DescriptorRealization n p m R) (Bhat : Matrix r p R) (Chat : Matrix m r R)
    (Phat Qhat : Matrix r r R) (M N : Matrix n r R) :
    (wilsonGradA sys.E Phat Qhat M N = 0 ∧ wilsonGradB sys.B Bhat Qhat N = 0 ∧
      wilsonGradC sys.C Chat Phat M = 0) ↔
      IsWilsonStationary sys Bhat Chat Phat Qhat M N := by
  have h2 : (2 : R) ≠ 0 := NeZero.ne (2 : R)
  rw [isWilsonStationary_iff]
  refine ⟨fun ⟨hA, hB, hC⟩ ↦ ⟨?_, ?_, ?_⟩, fun ⟨h1, h2', h3⟩ ↦ ?_⟩
  · ext i j; have hij := congrFun (congrFun hA i) j
    rw [wilsonGradA_apply, Matrix.zero_apply] at hij
    simpa only [Matrix.add_apply, Matrix.zero_apply] using (mul_eq_zero.mp hij).resolve_left h2
  · ext i j; have hij := congrFun (congrFun hB i) j
    rw [wilsonGradB_apply, Matrix.zero_apply] at hij
    simpa only [Matrix.add_apply, Matrix.zero_apply] using (mul_eq_zero.mp hij).resolve_left h2
  · ext i j; have hij := congrFun (congrFun hC i) j
    rw [wilsonGradC_apply, Matrix.zero_apply] at hij
    simpa only [Matrix.sub_apply, Matrix.zero_apply] using (mul_eq_zero.mp hij).resolve_left h2
  · simp [wilsonGradA_def, wilsonGradB_def, wilsonGradC_def, h1, h2', h3]

/-- **Directional-pairing characterization of Wilson stationarity**: over any commutative ring
without zero divisors in which $2 \ne 0$, the Frobenius directional derivative pairing vanishes for
all tangent perturbations `(dA, dB, dC)` if and only if `IsWilsonStationary` holds. -/
theorem isWilsonStationary_iff_forall_directional_zero
    {n r p m R : Type*} [Fintype n] [Fintype r] [Fintype p] [Fintype m]
    [CommRing R] [NoZeroDivisors R] [NeZero (2 : R)]
    (sys : DescriptorRealization n p m R) (Bhat : Matrix r p R) (Chat : Matrix m r R)
    (Phat Qhat : Matrix r r R) (M N : Matrix n r R) :
    (∀ (dA : Matrix r r R) (dB : Matrix r p R) (dC : Matrix m r R),
      ((wilsonGradA sys.E Phat Qhat M N)ᵀ * dA).trace +
        ((wilsonGradB sys.B Bhat Qhat N)ᵀ * dB).trace +
        ((wilsonGradC sys.C Chat Phat M)ᵀ * dC).trace = 0) ↔
      IsWilsonStationary sys Bhat Chat Phat Qhat M N := by
  rw [← wilsonGrad_eq_zero_iff_isWilsonStationary]
  refine ⟨fun hall ↦ ?_, fun ⟨hA, hB, hC⟩ _ _ _ ↦ by simp [hA, hB, hC]⟩
  classical
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simpa only [Matrix.mul_zero, Matrix.trace_zero, add_zero, trace_transpose_mul_single,
      Matrix.zero_apply] using hall (Matrix.single i j 1) 0 0
  · ext i j
    simpa only [Matrix.mul_zero, Matrix.trace_zero, zero_add, add_zero,
      trace_transpose_mul_single, Matrix.zero_apply] using hall 0 (Matrix.single i j 1) 0
  · ext i j
    simpa only [Matrix.mul_zero, Matrix.trace_zero, zero_add, trace_transpose_mul_single,
      Matrix.zero_apply] using hall 0 0 (Matrix.single i j 1)

end StationarityCharacterization

/-! ### 2. Wilson Oblique Projection Factors and Reduced-Matrix Recovery -/

section WilsonProjDefs

variable {n r R : Type*} [Fintype r] [DecidableEq r] [CommRing R]

/-- Right Wilson projection factor $V = M \hat P^{-1}$. -/
noncomputable def wilsonRightProj (M : Matrix n r R) (Phat : Matrix r r R) : Matrix n r R :=
  M * Phat⁻¹

/-- Definitional expansion of `wilsonRightProj`. -/
theorem wilsonRightProj_def (M : Matrix n r R) (Phat : Matrix r r R) :
    wilsonRightProj M Phat = M * Phat⁻¹ := rfl

/-- Left Wilson projection factor $W = -N (\hat Q^{-1})^\mathsf{T}$, so that
$W^\mathsf{T} = -\hat Q^{-1} N^\mathsf{T}$. -/
noncomputable def wilsonLeftProj (N : Matrix n r R) (Qhat : Matrix r r R) : Matrix n r R :=
  -(N * (Qhat⁻¹)ᵀ)

/-- Definitional expansion of `wilsonLeftProj`. -/
theorem wilsonLeftProj_def (N : Matrix n r R) (Qhat : Matrix r r R) :
    wilsonLeftProj N Qhat = -(N * (Qhat⁻¹)ᵀ) := rfl

@[simp, grind =]
theorem transpose_wilsonLeftProj (N : Matrix n r R) (Qhat : Matrix r r R) :
    (wilsonLeftProj N Qhat)ᵀ = -(Qhat⁻¹ * Nᵀ) := by
  simp [wilsonLeftProj_def, transpose_mul]

end WilsonProjDefs

section WilsonTheorems

variable {n r p m R : Type*} [Fintype n] [Fintype r] [DecidableEq r] [CommRing R]

/-- **Wilson $E$-biorthogonality**: under `IsWilsonStationary` with invertible $\hat P, \hat Q$,
$V = M \hat P^{-1}$ and $W^\mathsf{T} = -\hat Q^{-1} N^\mathsf{T}$ satisfy
$W^\mathsf{T} E V = I_r$. -/
theorem wilson_biorthogonal
    {sys : DescriptorRealization n p m R} {Bhat : Matrix r p R} {Chat : Matrix m r R}
    {Phat Qhat : Matrix r r R} {M N : Matrix n r R}
    (hW : IsWilsonStationary sys Bhat Chat Phat Qhat M N)
    (hP : IsUnit Phat) (hQ : IsUnit Qhat) :
    (wilsonLeftProj N Qhat)ᵀ * sys.E * wilsonRightProj M Phat = 1 := by
  have h1 : Nᵀ * sys.E * M = -(Qhat * Phat) := eq_neg_of_add_eq_zero_right hW.1
  have hPdet : IsUnit Phat.det := (isUnit_iff_isUnit_det Phat).mp hP
  have hQdet : IsUnit Qhat.det := (isUnit_iff_isUnit_det Qhat).mp hQ
  rw [show (wilsonLeftProj N Qhat)ᵀ * sys.E * wilsonRightProj M Phat =
    -(Qhat⁻¹ * (Nᵀ * sys.E * M) * Phat⁻¹) by
    simp [transpose_wilsonLeftProj, wilsonRightProj_def, Matrix.mul_assoc], h1]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, ← Matrix.mul_assoc]
  rw [Matrix.nonsing_inv_mul Qhat hQdet, Matrix.one_mul, Matrix.mul_nonsing_inv Phat hPdet]

/-- **Wilson oblique projector idempotence**: $(V W^\mathsf{T} E)^2 = V W^\mathsf{T} E$ under
`IsWilsonStationary` with invertible $\hat P, \hat Q$. -/
theorem wilson_obliqueProj_idem
    {sys : DescriptorRealization n p m R} {Bhat : Matrix r p R} {Chat : Matrix m r R}
    {Phat Qhat : Matrix r r R} {M N : Matrix n r R}
    (hW : IsWilsonStationary sys Bhat Chat Phat Qhat M N)
    (hP : IsUnit Phat) (hQ : IsUnit Qhat) :
    let proj := wilsonRightProj M Phat * (wilsonLeftProj N Qhat)ᵀ * sys.E
    proj * proj = proj := by
  intro proj
  rw [show proj * proj = wilsonRightProj M Phat *
    ((wilsonLeftProj N Qhat)ᵀ * sys.E * wilsonRightProj M Phat) *
    (wilsonLeftProj N Qhat)ᵀ * sys.E by simp only [proj, Matrix.mul_assoc],
    wilson_biorthogonal hW hP hQ, Matrix.mul_one]

/-- **Wilson input-matrix projection**: under `IsWilsonStationary` with invertible $\hat Q$,
$\hat B = W^\mathsf{T} B$. -/
theorem wilson_Bhat_eq
    {sys : DescriptorRealization n p m R} {Bhat : Matrix r p R} {Chat : Matrix m r R}
    {Phat Qhat : Matrix r r R} {M N : Matrix n r R}
    (hW : IsWilsonStationary sys Bhat Chat Phat Qhat M N) (hQ : IsUnit Qhat) :
    Bhat = (wilsonLeftProj N Qhat)ᵀ * sys.B := by
  have h2 : Qhat * Bhat = -(Nᵀ * sys.B) := eq_neg_of_add_eq_zero_left hW.2.1
  have hQdet : IsUnit Qhat.det := (isUnit_iff_isUnit_det Qhat).mp hQ
  rw [← Matrix.one_mul Bhat, ← Matrix.nonsing_inv_mul Qhat hQdet, Matrix.mul_assoc, h2]
  simp [transpose_wilsonLeftProj, Matrix.mul_assoc]

/-- **Wilson output-matrix projection**: under `IsWilsonStationary` with invertible $\hat P$,
$\hat C = C V$. -/
theorem wilson_Chat_eq
    {sys : DescriptorRealization n p m R} {Bhat : Matrix r p R} {Chat : Matrix m r R}
    {Phat Qhat : Matrix r r R} {M N : Matrix n r R}
    (hW : IsWilsonStationary sys Bhat Chat Phat Qhat M N) (hP : IsUnit Phat) :
    Chat = sys.C * wilsonRightProj M Phat := by
  have h3 : Chat * Phat = sys.C * M := sub_eq_zero.mp hW.2.2
  have hPdet : IsUnit Phat.det := (isUnit_iff_isUnit_det Phat).mp hP
  rw [← Matrix.mul_one Chat, ← Matrix.mul_nonsing_inv Phat hPdet, ← Matrix.mul_assoc, h3,
    wilsonRightProj_def, Matrix.mul_assoc]

/-- **Wilson state-matrix projection (controllability derivation)**: if $(M, \hat P)$ solve
$A M + E M \hat A^\mathsf{T} + B \hat B^\mathsf{T} = 0$ and
$\hat A \hat P + \hat P \hat A^\mathsf{T} + \hat B \hat B^\mathsf{T} = 0$, and
`IsWilsonStationary` holds with invertible $\hat P, \hat Q$, then $\hat A = W^\mathsf{T} A V$. -/
theorem wilson_Ahat_eq [Fintype p]
    {sys : DescriptorRealization n p m R} {Ahat : Matrix r r R} {Bhat : Matrix r p R}
    {Chat : Matrix m r R} {Phat Qhat : Matrix r r R} {M N : Matrix n r R}
    (hW : IsWilsonStationary sys Bhat Chat Phat Qhat M N)
    (hP : IsUnit Phat) (hQ : IsUnit Qhat)
    (hPhat_lyap : Ahat * Phat + Phat * Ahatᵀ + Bhat * Bhatᵀ = 0)
    (hM_sylv : sys.A * M + sys.E * M * Ahatᵀ + sys.B * Bhatᵀ = 0) :
    Ahat = (wilsonLeftProj N Qhat)ᵀ * sys.A * wilsonRightProj M Phat := by
  have hPdet : IsUnit Phat.det := (isUnit_iff_isUnit_det Phat).mp hP
  have hB : Bhat = (wilsonLeftProj N Qhat)ᵀ * sys.B := wilson_Bhat_eq hW hQ
  have hbio := wilson_biorthogonal hW hP hQ
  have hWE_M : (wilsonLeftProj N Qhat)ᵀ * sys.E * M = Phat := by
    rw [← Matrix.mul_one M, ← Matrix.nonsing_inv_mul Phat hPdet, ← Matrix.mul_assoc M,
      ← wilsonRightProj_def, ← Matrix.mul_assoc, hbio, Matrix.one_mul]
  have hproj : (wilsonLeftProj N Qhat)ᵀ * sys.A * M + Phat * Ahatᵀ + Bhat * Bhatᵀ = 0 := by
    rw [show (wilsonLeftProj N Qhat)ᵀ * sys.A * M + Phat * Ahatᵀ + Bhat * Bhatᵀ =
      (wilsonLeftProj N Qhat)ᵀ * (sys.A * M + sys.E * M * Ahatᵀ + sys.B * Bhatᵀ) by
      rw [Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, hWE_M, ← Matrix.mul_assoc, ← hB], hM_sylv, Matrix.mul_zero]
  have hAP : (wilsonLeftProj N Qhat)ᵀ * sys.A * M = Ahat * Phat := by
    simpa only [add_assoc, add_sub_cancel_right] using
      congrArg (· - (Phat * Ahatᵀ + Bhat * Bhatᵀ)) (hproj.trans hPhat_lyap.symm)
  rw [← Matrix.mul_one Ahat, ← Matrix.mul_nonsing_inv Phat hPdet, ← Matrix.mul_assoc, ← hAP,
    wilsonRightProj_def, Matrix.mul_assoc]

/-- **Wilson state-matrix projection (dual observability derivation)**: if $(N, \hat Q)$ solve
$A^\mathsf{T} N + E^\mathsf{T} N \hat A - C^\mathsf{T} \hat C = 0$ and
$\hat A^\mathsf{T} \hat Q + \hat Q \hat A + \hat C^\mathsf{T} \hat C = 0$, and
`IsWilsonStationary` holds with invertible $\hat P, \hat Q$, then $\hat A = W^\mathsf{T} A V$. -/
theorem wilson_Ahat_eq_dual [Fintype m]
    {sys : DescriptorRealization n p m R} {Ahat : Matrix r r R} {Bhat : Matrix r p R}
    {Chat : Matrix m r R} {Phat Qhat : Matrix r r R} {M N : Matrix n r R}
    (hW : IsWilsonStationary sys Bhat Chat Phat Qhat M N)
    (hP : IsUnit Phat) (hQ : IsUnit Qhat)
    (hQhat_lyap : Ahatᵀ * Qhat + Qhat * Ahat + Chatᵀ * Chat = 0)
    (hN_sylv : sys.Aᵀ * N + sys.Eᵀ * N * Ahat - sys.Cᵀ * Chat = 0) :
    Ahat = (wilsonLeftProj N Qhat)ᵀ * sys.A * wilsonRightProj M Phat := by
  have hQdet : IsUnit Qhat.det := (isUnit_iff_isUnit_det Qhat).mp hQ
  have hC : Chat = sys.C * wilsonRightProj M Phat := wilson_Chat_eq hW hP
  have hbio := wilson_biorthogonal hW hP hQ
  have hNEV : Nᵀ * sys.E * wilsonRightProj M Phat = -Qhat := by
    have h1 : Qhat * ((wilsonLeftProj N Qhat)ᵀ * sys.E * wilsonRightProj M Phat) =
        -(Nᵀ * sys.E * wilsonRightProj M Phat) := by
      simp only [transpose_wilsonLeftProj, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv Qhat hQdet, Matrix.one_mul]
    rw [hbio, Matrix.mul_one] at h1; exact neg_eq_iff_eq_neg.mp h1.symm
  have hNsylvT : Nᵀ * sys.A + Ahatᵀ * Nᵀ * sys.E - Chatᵀ * sys.C = 0 := by
    simpa only [transpose_sub, transpose_add, transpose_mul, transpose_transpose,
      transpose_zero, Matrix.mul_assoc] using congrArg Matrix.transpose hN_sylv
  have hproj : Nᵀ * sys.A * wilsonRightProj M Phat - Ahatᵀ * Qhat - Chatᵀ * Chat = 0 := by
    rw [show Nᵀ * sys.A * wilsonRightProj M Phat - Ahatᵀ * Qhat - Chatᵀ * Chat =
      (Nᵀ * sys.A + Ahatᵀ * Nᵀ * sys.E - Chatᵀ * sys.C) * wilsonRightProj M Phat by
      rw [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc Ahatᵀ, Matrix.mul_assoc Ahatᵀ,
        hNEV, Matrix.mul_neg, Matrix.mul_assoc Chatᵀ, ← hC]; abel, hNsylvT, Matrix.zero_mul]
  have hQA : -(Nᵀ * sys.A * wilsonRightProj M Phat) = Qhat * Ahat := by
    have h1 := congrArg (· + (Ahatᵀ * Qhat + Chatᵀ * Chat)) hproj
    have h1' : Nᵀ * sys.A * wilsonRightProj M Phat - Ahatᵀ * Qhat - Chatᵀ * Chat +
        (Ahatᵀ * Qhat + Chatᵀ * Chat) = Nᵀ * sys.A * wilsonRightProj M Phat := by abel
    rw [h1', zero_add] at h1
    exact (eq_neg_of_add_eq_zero_right (by
      rw [h1, show Ahatᵀ * Qhat + Chatᵀ * Chat + Qhat * Ahat =
        Ahatᵀ * Qhat + Qhat * Ahat + Chatᵀ * Chat by abel, hQhat_lyap])).symm
  rw [← Matrix.one_mul Ahat, ← Matrix.nonsing_inv_mul Qhat hQdet, Matrix.mul_assoc, ← hQA]
  simp [transpose_wilsonLeftProj, Matrix.mul_assoc]

end WilsonTheorems

section WilsonHermitianProj

/-- Hermitian left Wilson projection factor $W = -N (\hat Q^{-1})^\mathrm{H}$, so that
$W^\mathrm{H} = -\hat Q^{-1} N^\mathrm{H}$. -/
noncomputable def wilsonLeftProjHerm {n r R : Type*} [Fintype r] [DecidableEq r]
    [CommRing R] [StarRing R] (N : Matrix n r R) (Qhat : Matrix r r R) : Matrix n r R :=
  -(N * (Qhat⁻¹)ᴴ)

/-- Definitional expansion of `wilsonLeftProjHerm`. -/
theorem wilsonLeftProjHerm_def {n r R : Type*} [Fintype r] [DecidableEq r]
    [CommRing R] [StarRing R] (N : Matrix n r R) (Qhat : Matrix r r R) :
    wilsonLeftProjHerm N Qhat = -(N * (Qhat⁻¹)ᴴ) := rfl

@[simp, grind =] theorem conjTranspose_wilsonLeftProjHerm {n r R : Type*} [Fintype r]
    [DecidableEq r] [CommRing R] [StarRing R] (N : Matrix n r R) (Qhat : Matrix r r R) :
    (wilsonLeftProjHerm N Qhat)ᴴ = -(Qhat⁻¹ * Nᴴ) := by
  simp [wilsonLeftProjHerm_def, conjTranspose_mul]

@[simp, grind =] theorem wilsonLeftProjHerm_of_trivialStar {n r R : Type*} [Fintype r]
    [DecidableEq r] [CommRing R] [StarRing R] [TrivialStar R]
    (N : Matrix n r R) (Qhat : Matrix r r R) :
    wilsonLeftProjHerm N Qhat = wilsonLeftProj N Qhat := by
  simp [wilsonLeftProjHerm_def, wilsonLeftProj_def]

section WilsonHermitianTheorems

variable {n r p m R : Type*} [Fintype n] [Fintype r] [DecidableEq r] [CommRing R] [StarRing R]

/-- **Hermitian Wilson $E$-biorthogonality**: under `IsHermitianWilsonStationary` with invertible
$\hat P, \hat Q$, $V = M \hat P^{-1}$ and $W^\mathrm{H} = -\hat Q^{-1} N^\mathrm{H}$ satisfy
$W^\mathrm{H} E V = I_r$. -/
theorem wilsonHerm_biorthogonal {sys : DescriptorRealization n p m R}
    {Bhat : Matrix r p R} {Chat : Matrix m r R} {Phat Qhat : Matrix r r R} {M N : Matrix n r R}
    (hW : IsHermitianWilsonStationary sys Bhat Chat Phat Qhat M N)
    (hP : IsUnit Phat) (hQ : IsUnit Qhat) :
    (wilsonLeftProjHerm N Qhat)ᴴ * sys.E * wilsonRightProj M Phat = 1 := by
  have h1 : Nᴴ * sys.E * M = -(Qhat * Phat) := eq_neg_of_add_eq_zero_right hW.1
  have hPdet : IsUnit Phat.det := (isUnit_iff_isUnit_det Phat).mp hP
  have hQdet : IsUnit Qhat.det := (isUnit_iff_isUnit_det Qhat).mp hQ
  rw [show (wilsonLeftProjHerm N Qhat)ᴴ * sys.E * wilsonRightProj M Phat =
    -(Qhat⁻¹ * (Nᴴ * sys.E * M) * Phat⁻¹) by
    simp [conjTranspose_wilsonLeftProjHerm, wilsonRightProj_def, Matrix.mul_assoc], h1]
  simp only [Matrix.mul_neg, Matrix.neg_mul, neg_neg, ← Matrix.mul_assoc]
  rw [Matrix.nonsing_inv_mul Qhat hQdet, Matrix.one_mul, Matrix.mul_nonsing_inv Phat hPdet]

/-- **Hermitian Wilson oblique projector idempotence**: $(V W^\mathrm{H} E)^2 = V W^\mathrm{H} E$
under `IsHermitianWilsonStationary` with invertible $\hat P, \hat Q$. -/
theorem wilsonHerm_obliqueProj_idem {sys : DescriptorRealization n p m R}
    {Bhat : Matrix r p R} {Chat : Matrix m r R} {Phat Qhat : Matrix r r R} {M N : Matrix n r R}
    (hW : IsHermitianWilsonStationary sys Bhat Chat Phat Qhat M N)
    (hP : IsUnit Phat) (hQ : IsUnit Qhat) :
    let proj := wilsonRightProj M Phat * (wilsonLeftProjHerm N Qhat)ᴴ * sys.E
    proj * proj = proj := by
  intro proj
  rw [show proj * proj = wilsonRightProj M Phat *
    ((wilsonLeftProjHerm N Qhat)ᴴ * sys.E * wilsonRightProj M Phat) *
    (wilsonLeftProjHerm N Qhat)ᴴ * sys.E by simp only [proj, Matrix.mul_assoc],
    wilsonHerm_biorthogonal hW hP hQ, Matrix.mul_one]

/-- **Hermitian Wilson input-matrix projection**: under `IsHermitianWilsonStationary` with
invertible $\hat Q$, $\hat B = W^\mathrm{H} B$. -/
theorem wilsonHerm_Bhat_eq {sys : DescriptorRealization n p m R}
    {Bhat : Matrix r p R} {Chat : Matrix m r R} {Phat Qhat : Matrix r r R} {M N : Matrix n r R}
    (hW : IsHermitianWilsonStationary sys Bhat Chat Phat Qhat M N) (hQ : IsUnit Qhat) :
    Bhat = (wilsonLeftProjHerm N Qhat)ᴴ * sys.B := by
  have h2 : Qhat * Bhat = -(Nᴴ * sys.B) := eq_neg_of_add_eq_zero_left hW.2.1
  have hQdet : IsUnit Qhat.det := (isUnit_iff_isUnit_det Qhat).mp hQ
  rw [← Matrix.one_mul Bhat, ← Matrix.nonsing_inv_mul Qhat hQdet, Matrix.mul_assoc, h2]
  simp [conjTranspose_wilsonLeftProjHerm, Matrix.mul_assoc]

/-- **Hermitian Wilson output-matrix projection**: under `IsHermitianWilsonStationary` with
invertible $\hat P$, $\hat C = C V$. -/
theorem wilsonHerm_Chat_eq {sys : DescriptorRealization n p m R}
    {Bhat : Matrix r p R} {Chat : Matrix m r R} {Phat Qhat : Matrix r r R} {M N : Matrix n r R}
    (hW : IsHermitianWilsonStationary sys Bhat Chat Phat Qhat M N) (hP : IsUnit Phat) :
    Chat = sys.C * wilsonRightProj M Phat := by
  have h3 : Chat * Phat = sys.C * M := sub_eq_zero.mp hW.2.2
  have hPdet : IsUnit Phat.det := (isUnit_iff_isUnit_det Phat).mp hP
  rw [← Matrix.mul_one Chat, ← Matrix.mul_nonsing_inv Phat hPdet, ← Matrix.mul_assoc, h3,
    wilsonRightProj_def, Matrix.mul_assoc]

/-- **Hermitian Wilson state-matrix projection (controllability derivation)**: if $(M, \hat P)$
solve $A M + E M \hat A^\mathrm{H} + B \hat B^\mathrm{H} = 0$ and
$\hat A \hat P + \hat P \hat A^\mathrm{H} + \hat B \hat B^\mathrm{H} = 0$, and
`IsHermitianWilsonStationary` holds with invertible $\hat P, \hat Q$, then
$\hat A = W^\mathrm{H} A V$. -/
theorem wilsonHerm_Ahat_eq [Fintype p] {sys : DescriptorRealization n p m R}
    {Ahat : Matrix r r R} {Bhat : Matrix r p R} {Chat : Matrix m r R}
    {Phat Qhat : Matrix r r R} {M N : Matrix n r R}
    (hW : IsHermitianWilsonStationary sys Bhat Chat Phat Qhat M N)
    (hP : IsUnit Phat) (hQ : IsUnit Qhat)
    (hPhat_lyap : Ahat * Phat + Phat * Ahatᴴ + Bhat * Bhatᴴ = 0)
    (hM_sylv : sys.A * M + sys.E * M * Ahatᴴ + sys.B * Bhatᴴ = 0) :
    Ahat = (wilsonLeftProjHerm N Qhat)ᴴ * sys.A * wilsonRightProj M Phat := by
  have hPdet : IsUnit Phat.det := (isUnit_iff_isUnit_det Phat).mp hP
  have hB : Bhat = (wilsonLeftProjHerm N Qhat)ᴴ * sys.B := wilsonHerm_Bhat_eq hW hQ
  have hbio := wilsonHerm_biorthogonal hW hP hQ
  have hWE_M : (wilsonLeftProjHerm N Qhat)ᴴ * sys.E * M = Phat := by
    rw [← Matrix.mul_one M, ← Matrix.nonsing_inv_mul Phat hPdet, ← Matrix.mul_assoc M,
      ← wilsonRightProj_def, ← Matrix.mul_assoc, hbio, Matrix.one_mul]
  have hproj : (wilsonLeftProjHerm N Qhat)ᴴ * sys.A * M + Phat * Ahatᴴ + Bhat * Bhatᴴ = 0 := by
    rw [show (wilsonLeftProjHerm N Qhat)ᴴ * sys.A * M + Phat * Ahatᴴ + Bhat * Bhatᴴ =
      (wilsonLeftProjHerm N Qhat)ᴴ * (sys.A * M + sys.E * M * Ahatᴴ + sys.B * Bhatᴴ) by
      rw [Matrix.mul_add, Matrix.mul_add, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, hWE_M, ← Matrix.mul_assoc, ← hB], hM_sylv, Matrix.mul_zero]
  have hAP : (wilsonLeftProjHerm N Qhat)ᴴ * sys.A * M = Ahat * Phat := by
    simpa only [add_assoc, add_sub_cancel_right] using
      congrArg (· - (Phat * Ahatᴴ + Bhat * Bhatᴴ)) (hproj.trans hPhat_lyap.symm)
  rw [← Matrix.mul_one Ahat, ← Matrix.mul_nonsing_inv Phat hPdet, ← Matrix.mul_assoc, ← hAP,
    wilsonRightProj_def, Matrix.mul_assoc]

/-- **Hermitian Wilson state-matrix projection (observability derivation)**: if $(N, \hat Q)$
solve $A^\mathrm{H} N + E^\mathrm{H} N \hat A - C^\mathrm{H} \hat C = 0$ and
$\hat A^\mathrm{H} \hat Q + \hat Q \hat A + \hat C^\mathrm{H} \hat C = 0$, and
`IsHermitianWilsonStationary` holds with invertible $\hat P, \hat Q$, then
$\hat A = W^\mathrm{H} A V$. -/
theorem wilsonHerm_Ahat_eq_dual [Fintype m] {sys : DescriptorRealization n p m R}
    {Ahat : Matrix r r R} {Bhat : Matrix r p R} {Chat : Matrix m r R}
    {Phat Qhat : Matrix r r R} {M N : Matrix n r R}
    (hW : IsHermitianWilsonStationary sys Bhat Chat Phat Qhat M N)
    (hP : IsUnit Phat) (hQ : IsUnit Qhat)
    (hQhat_lyap : Ahatᴴ * Qhat + Qhat * Ahat + Chatᴴ * Chat = 0)
    (hN_sylv : sys.Aᴴ * N + sys.Eᴴ * N * Ahat - sys.Cᴴ * Chat = 0) :
    Ahat = (wilsonLeftProjHerm N Qhat)ᴴ * sys.A * wilsonRightProj M Phat := by
  have hQdet : IsUnit Qhat.det := (isUnit_iff_isUnit_det Qhat).mp hQ
  have hC : Chat = sys.C * wilsonRightProj M Phat := wilsonHerm_Chat_eq hW hP
  have hbio := wilsonHerm_biorthogonal hW hP hQ
  have hNEV : Nᴴ * sys.E * wilsonRightProj M Phat = -Qhat := by
    have h1 : Qhat * ((wilsonLeftProjHerm N Qhat)ᴴ * sys.E * wilsonRightProj M Phat) =
        -(Nᴴ * sys.E * wilsonRightProj M Phat) := by
      simp only [conjTranspose_wilsonLeftProjHerm, Matrix.mul_neg, Matrix.neg_mul,
        ← Matrix.mul_assoc, Matrix.mul_nonsing_inv Qhat hQdet, Matrix.one_mul]
    rw [hbio, Matrix.mul_one] at h1; exact neg_eq_iff_eq_neg.mp h1.symm
  have hNsylvH : Nᴴ * sys.A + Ahatᴴ * Nᴴ * sys.E - Chatᴴ * sys.C = 0 := by
    simpa only [conjTranspose_sub, conjTranspose_add, conjTranspose_mul,
      conjTranspose_conjTranspose, conjTranspose_zero, Matrix.mul_assoc] using
      congrArg Matrix.conjTranspose hN_sylv
  have hproj : Nᴴ * sys.A * wilsonRightProj M Phat - Ahatᴴ * Qhat - Chatᴴ * Chat = 0 := by
    rw [show Nᴴ * sys.A * wilsonRightProj M Phat - Ahatᴴ * Qhat - Chatᴴ * Chat =
      (Nᴴ * sys.A + Ahatᴴ * Nᴴ * sys.E - Chatᴴ * sys.C) * wilsonRightProj M Phat by
      rw [Matrix.sub_mul, Matrix.add_mul, Matrix.mul_assoc Ahatᴴ, Matrix.mul_assoc Ahatᴴ,
        hNEV, Matrix.mul_neg, Matrix.mul_assoc Chatᴴ, ← hC]; abel, hNsylvH, Matrix.zero_mul]
  have hQA : -(Nᴴ * sys.A * wilsonRightProj M Phat) = Qhat * Ahat := by
    have h1 := congrArg (· + (Ahatᴴ * Qhat + Chatᴴ * Chat)) hproj
    have h1' : Nᴴ * sys.A * wilsonRightProj M Phat - Ahatᴴ * Qhat - Chatᴴ * Chat +
        (Ahatᴴ * Qhat + Chatᴴ * Chat) = Nᴴ * sys.A * wilsonRightProj M Phat := by abel
    rw [h1', zero_add] at h1
    exact (eq_neg_of_add_eq_zero_right (by
      rw [h1, show Ahatᴴ * Qhat + Chatᴴ * Chat + Qhat * Ahat =
        Ahatᴴ * Qhat + Qhat * Ahat + Chatᴴ * Chat by abel, hQhat_lyap])).symm
  rw [← Matrix.one_mul Ahat, ← Matrix.nonsing_inv_mul Qhat hQdet, Matrix.mul_assoc, ← hQA]
  simp [conjTranspose_wilsonLeftProjHerm, Matrix.mul_assoc]

end WilsonHermitianTheorems

end WilsonHermitianProj

end Papers.arxiv_2101_04566
