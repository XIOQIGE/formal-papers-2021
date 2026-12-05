module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nandini Negi, Aranya Chakrabortty,
   "Optimal Co-Designs of Communication and Control in Bandwidth-Constrained Cyber-Physical
   Systems", arXiv:2102.02403 (v1), https://arxiv.org/abs/2102.02403. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2102_02403.StabilityLyapunov

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic

/-!
# `\mathcal{H}_2` Cost Gradient Operators and `L^2`-Operator Matrix Calculus

This module formalizes the trace-Hadamard identity, the auxiliary gradient matrix `G`, the
Frobenius gradient operator `\nabla J(K)`, and the master Lyapunov derivative calculus under the
`L^2`-operator norm from Section III-B (``–``) and Appendix C
(`(60)`–`(65)`) of Nandini Negi and Aranya Chakrabortty, *Optimal Co-Designs of Communication and
Control in Bandwidth-Constrained Cyber-Physical Systems* (`arXiv:2102.02403v1`).

## Main declarations

- `Papers.arxiv_2102_02403.trace_hadamard_transpose_mul`: trace-Hadamard transpose identity
  `\mathrm{Tr}((X \circ Y)^T Z) = \mathrm{Tr}(X^T (Y \circ Z))`.
- `Papers.arxiv_2102_02403.gradientG`: auxiliary gradient matrix
  `G(K, \tau_o, c) = R \tilde{C}(K, c) - \mathcal{B}^T P`.
- `Papers.arxiv_2102_02403.h2GradK`: matrix gradient expression
  `\nabla J(K) = 2 ((G L N_d(c)) \circ \mathcal{I}_d + (G L N_o) \circ \mathcal{I}_o)`.
- `Papers.arxiv_2102_02403.hasFDerivAt_trace_lyapunovRightSolve_comp`: master Fréchet
  derivative formula for `x \mapsto \mathrm{Tr}(B_w^T P(x) B_w)`.
- `Papers.arxiv_2102_02403.differentiableAt_h2Cost_l2Op`,
  `Papers.arxiv_2102_02403.differentiableOn_h2Cost_l2Op`: joint differentiability of `h2Cost`
  on `InStabilitySetOpen` under `Matrix.Norms.L2Operator`.

## Source correspondence

- ``, ``, eqs. `(25)`–`(27)`, and Appendix C eqs. `(60)`–`(65)`.

## Formalization Notes

None in this section.
-/

@[expose] public section

namespace Papers.arxiv_2102_02403

open scoped Matrix MatrixOrder Topology

/-! ### 1. Trace-Hadamard Identity and Gradient Operators -/

section Definitions

/-- Trace-Hadamard transpose identity
`\mathrm{Tr}((X \circ Y)^T Z) = \mathrm{Tr}(X^T (Y \circ Z))`. -/
theorem trace_hadamard_transpose_mul {α β : Type*} [Fintype α] [Fintype β]
    (X Y Z : Matrix α β ℝ) :
    ((X ⊙ Y)ᵀ * Z).trace = (Xᵀ * (Y ⊙ Z)).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.hadamard_apply]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Trace symmetry identity: when `L` is symmetric,
`\mathrm{Tr}((A^T B + B^T A) L) = 2 \mathrm{Tr}(A^T B L)`. -/
theorem trace_transpose_mul_add_right_symm {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (A B : Matrix ι₁ ι₂ ℝ) {L : Matrix ι₂ ι₂ ℝ} (hL : L.IsSymm) :
    (Aᵀ * B * L + Bᵀ * A * L).trace = 2 * (Aᵀ * B * L).trace := by
  rw [Matrix.trace_add]
  have hswap : (Bᵀ * A * L).trace = (Aᵀ * B * L).trace := by
    calc (Bᵀ * A * L).trace
        = ((Bᵀ * A * L)ᵀ).trace := (Matrix.trace_transpose _).symm
      _ = (L * (Aᵀ * B)).trace := by
            simp [Matrix.transpose_mul, Matrix.mul_assoc, hL.eq]
      _ = (Aᵀ * B * L).trace := Matrix.trace_mul_comm _ _
  rw [hswap, two_mul]

/-- Auxiliary gradient matrix `G(K, \tau_o, c) = R \tilde{C}(K, c) - \mathcal{B}^T P`. -/
noncomputable def gradientG {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) (tauO c : ℝ) : Matrix (Fin m) (DiscIdx N n) ℝ :=
  wts.R * tildeC T K c - (scriptB N plant.B)ᵀ * lyapunovP (N := N) wts T K tauO c

theorem gradientG_def {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) (tauO c : ℝ) :
    gradientG (N := N) wts T K tauO c =
      wts.R * tildeC T K c - (scriptB N plant.B)ᵀ * lyapunovP (N := N) wts T K tauO c := rfl

@[simp]
theorem gradientG_apply {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) (tauO c : ℝ) (i : Fin m) (q : DiscIdx N n) :
    gradientG (N := N) wts T K tauO c i q =
      (wts.R * tildeC T K c) i q -
        ((scriptB N plant.B)ᵀ * lyapunovP (N := N) wts T K tauO c) i q := rfl

/-- Matrix gradient of `K \mapsto J(K, \tau_o, c)`:
`\nabla J(K) = 2 ((G L N_d(c)) \circ \mathcal{I}_d + (G L N_o) \circ \mathcal{I}_o)`. -/
noncomputable def h2GradK {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) (tauO c : ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  2 • ((gradientG (N := N) wts T K tauO c * lyapunovL (N := N) plant T K tauO c *
          ndMat N n c) ⊙ interLayerMask T +
        (gradientG (N := N) wts T K tauO c * lyapunovL (N := N) plant T K tauO c *
          noMat N n) ⊙ intraLayerMask T)

theorem h2GradK_def {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) (tauO c : ℝ) :
    h2GradK (N := N) wts T K tauO c =
      2 • ((gradientG (N := N) wts T K tauO c * lyapunovL (N := N) plant T K tauO c *
              ndMat N n c) ⊙ interLayerMask T +
            (gradientG (N := N) wts T K tauO c * lyapunovL (N := N) plant T K tauO c *
              noMat N n) ⊙ intraLayerMask T) := rfl

@[simp]
theorem h2GradK_apply {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) (tauO c : ℝ) (i : Fin m) (j : Fin n) :
    h2GradK (N := N) wts T K tauO c i j =
      2 * ((gradientG (N := N) wts T K tauO c * lyapunovL (N := N) plant T K tauO c *
              ndMat N n c) i j * interLayerMask T i j +
            (gradientG (N := N) wts T K tauO c * lyapunovL (N := N) plant T K tauO c *
              noMat N n) i j * intraLayerMask T i j) := by
  simp [h2GradK_def]
  ring

/-- Linear equivalence between `EuclideanSpace ℝ (Fin m × Fin n)` and `Matrix (Fin m) (Fin n) ℝ`
for transferring Fréchet derivatives between operator and Frobenius matrix norms. -/
noncomputable def euclidToMat (m n : ℕ) :
    EuclideanSpace ℝ (Fin m × Fin n) ≃ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ where
  toFun v := Matrix.of fun i j ↦ v (i, j)
  invFun A := WithLp.toLp 2 (fun ij : Fin m × Fin n ↦ A ij.1 ij.2)
  map_add' _ _ := by ext i j; rfl
  map_smul' _ _ := by ext i j; rfl
  left_inv v := by ext ⟨i, j⟩; rfl
  right_inv A := by ext i j; rfl

@[simp]
theorem euclidToMat_apply {m n : ℕ} (v : EuclideanSpace ℝ (Fin m × Fin n)) (i : Fin m) (j : Fin n) :
    euclidToMat m n v i j = v (i, j) := rfl

@[simp]
theorem euclidToMat_symm_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (ij : Fin m × Fin n) :
    (euclidToMat m n).symm A ij = A ij.1 ij.2 := rfl

end Definitions

/-! ### 2. `L^2`-Operator Matrix Calculus and Master Lyapunov Cost Derivative -/

section L2OpCalculus

open scoped Matrix.Norms.L2Operator

/-- Continuous linear transpose operator `A ↦ Aᵀ` on real matrices under `L2Operator`. -/
noncomputable def transposeCLM (α β : Type*) [Fintype α] [Fintype β] :
    Matrix α β ℝ →L[ℝ] Matrix β α ℝ :=
  ({ toFun := fun A ↦ Aᵀ
     map_add' := fun _ _ ↦ Matrix.transpose_add _ _
     map_smul' := fun _ _ ↦ Matrix.transpose_smul _ _ } :
    Matrix α β ℝ →ₗ[ℝ] Matrix β α ℝ).toContinuousLinearMap

@[simp]
theorem transposeCLM_apply {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℝ) :
    transposeCLM α β A = Aᵀ := rfl

private noncomputable def mulCLM (α β γ : Type*) [Fintype α] [Fintype β] [Fintype γ] :
    Matrix α β ℝ →L[ℝ] (Matrix β γ ℝ →L[ℝ] Matrix α γ ℝ) :=
  ({ toFun := fun A ↦
       ({ toFun := fun B ↦ A * B
          map_add' := fun _ _ ↦ Matrix.mul_add _ _ _
          map_smul' := fun _ _ ↦ Matrix.mul_smul _ _ _ } :
         Matrix β γ ℝ →ₗ[ℝ] Matrix α γ ℝ).toContinuousLinearMap
     map_add' := fun A₁ A₂ ↦ by
       ext B i j
       simp [Matrix.add_mul]
     map_smul' := fun r A ↦ by
       ext B i j
       simp [Matrix.smul_mul] } :
    Matrix α β ℝ →ₗ[ℝ] (Matrix β γ ℝ →L[ℝ] Matrix α γ ℝ)).toContinuousLinearMap

/-- Left matrix multiplication `B ↦ A * B` as a continuous linear map. -/
noncomputable def mulLeftCLM {α β γ : Type*} [Fintype β] [Fintype γ]
    (A : Matrix α β ℝ) :
    Matrix β γ ℝ →L[ℝ] Matrix α γ ℝ :=
  ({ toFun := fun B ↦ A * B
     map_add' := fun _ _ ↦ Matrix.mul_add _ _ _
     map_smul' := fun _ _ ↦ Matrix.mul_smul _ _ _ } :
    Matrix β γ ℝ →ₗ[ℝ] Matrix α γ ℝ).toContinuousLinearMap

@[simp]
theorem mulLeftCLM_apply {α β γ : Type*} [Fintype β] [Fintype γ]
    (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    mulLeftCLM A B = A * B := rfl

/-- Right matrix multiplication `A ↦ A * B` as a continuous linear map. -/
noncomputable def mulRightCLM {α β γ : Type*} [Fintype α] [Fintype β]
    (B : Matrix β γ ℝ) :
    Matrix α β ℝ →L[ℝ] Matrix α γ ℝ :=
  ({ toFun := fun A ↦ A * B
     map_add' := fun _ _ ↦ Matrix.add_mul _ _ _
     map_smul' := fun _ _ ↦ Matrix.smul_mul _ _ _ } :
    Matrix α β ℝ →ₗ[ℝ] Matrix α γ ℝ).toContinuousLinearMap

@[simp]
theorem mulRightCLM_apply {α β γ : Type*} [Fintype α] [Fintype β]
    (B : Matrix β γ ℝ) (A : Matrix α β ℝ) :
    mulRightCLM B A = A * B := rfl

/-- Continuous linear trace-sandwich functional `X ↦ \mathrm{Tr}(B_w^T X B_w)`. -/
noncomputable def traceSandwichCLM (N r n : ℕ)
    (Bw : Matrix (DiscIdx N n) (Fin r) ℝ) :
    Matrix (DiscIdx N n) (DiscIdx N n) ℝ →L[ℝ] ℝ :=
  ({ toFun := fun X ↦ (Bwᵀ * X * Bw).trace
     map_add' := fun X Y ↦ by
       simp [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add]
     map_smul' := fun c X ↦ by
       simp [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul] } :
    Matrix (DiscIdx N n) (DiscIdx N n) ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap

@[simp]
theorem traceSandwichCLM_apply (N r n : ℕ)
    (Bw : Matrix (DiscIdx N n) (Fin r) ℝ) (X : Matrix (DiscIdx N n) (DiscIdx N n) ℝ) :
    traceSandwichCLM N r n Bw X = (Bwᵀ * X * Bw).trace := rfl

/-- Product rule for the Fréchet derivative of matrix multiplication under `L2Operator`. -/
theorem hasFDerivAt_matMul {E α β γ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype α] [Fintype β] [Fintype γ]
    {f : E → Matrix α β ℝ} {g : E → Matrix β γ ℝ}
    {f' : E →L[ℝ] Matrix α β ℝ} {g' : E →L[ℝ] Matrix β γ ℝ} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ f y * g y)
      ((mulLeftCLM (f x)).comp g' + (mulRightCLM (g x)).comp f') x := by
  classical
  have hclm := ((mulCLM α β γ).hasFDerivAt.comp x hf).clm_apply hg
  refine hclm.congr_fderiv ?_
  ext v i j
  simp [mulLeftCLM, mulRightCLM, mulCLM, add_comm]

/-- Chain rule for the Fréchet derivative of matrix transposition under `L2Operator`. -/
theorem hasFDerivAt_transpose {E α β : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype α] [Fintype β]
    {f : E → Matrix α β ℝ} {f' : E →L[ℝ] Matrix α β ℝ} {x : E}
    (hf : HasFDerivAt f f' x) :
    HasFDerivAt (fun y ↦ (f y)ᵀ) ((transposeCLM α β).comp f') x := by
  classical
  exact (transposeCLM α β).hasFDerivAt.comp x hf

/-- Scalar derivative of matrix transposition along a real curve. -/
theorem hasDerivAt_transpose {α β : Type*} [Finite α] [Finite β]
    {f : ℝ → Matrix α β ℝ} {f' : Matrix α β ℝ} {x : ℝ}
    (hf : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ (f t)ᵀ) f'ᵀ x := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  classical
  have h := (hasFDerivAt_transpose hf.hasFDerivAt).hasDerivAt
  convert h using 1
  simp [transposeCLM]

/-- Continuous linear map `v \mapsto (\Gamma v) \otimes I_n`. -/
noncomputable def ndMatCLM (N n : ℕ) :
    (Fin N → ℝ) →L[ℝ] Matrix (DiscIdx N n) (Fin n) ℝ :=
  ({ toFun := fun v ↦ vecKronId N n (gammaMat N *ᵥ v)
     map_add' := fun v w ↦ by
       ext ⟨i, a⟩ b
       simp only [vecKronId_apply, Matrix.mulVec_add, Pi.add_apply, Matrix.add_apply]
       split_ifs <;> simp
     map_smul' := fun r v ↦ by
       ext ⟨i, a⟩ b
       simp only [vecKronId_apply, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul,
         Matrix.smul_apply]
       split_ifs <;> simp } :
    (Fin N → ℝ) →ₗ[ℝ] Matrix (DiscIdx N n) (Fin n) ℝ).toContinuousLinearMap

/-- Scalar derivative `N_d'(c)` of `c \mapsto N_d(c)`. -/
theorem hasDerivAt_ndMat (N n : ℕ) (c : ℝ) :
    HasDerivAt (ndMat N n) (dNdMat N n c) c := by
  have hnu : HasDerivAt (nuVec N) (dNuVec N c) c :=
    hasDerivAt_pi.2 fun k ↦ hasDerivAt_nuVec N c k
  exact (ndMatCLM N n).hasFDerivAt.comp_hasDerivAt c hnu

/-- Master Lyapunov cost derivative identity: for any differentiable curves `(Afn, Qfn)` with
`Afn x₀` Hurwitz stable, the derivative of `x \mapsto \mathrm{Tr}(B_w^T P(x) B_w)` at `x₀` in
direction `v` equals `\mathrm{Tr}(((dA v)^T P₀ + P₀ (dA v) + dQ v) L₀)`. -/
theorem hasFDerivAt_trace_lyapunovRightSolve_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N n r : ℕ}
    {Afn Qfn : E → Matrix (DiscIdx N n) (DiscIdx N n) ℝ}
    {dA dQ : E →L[ℝ] Matrix (DiscIdx N n) (DiscIdx N n) ℝ}
    {x₀ : E}
    (hA : HasFDerivAt Afn dA x₀) (hQ : HasFDerivAt Qfn dQ x₀)
    (hAhurw : (Afn x₀).IsHurwitzStable)
    (Bw : Matrix (DiscIdx N n) (Fin r) ℝ) :
    let P₀ := lyapunovRightSolve (Afn x₀)ᵀ (-Qfn x₀)
    let L₀ := lyapunovRightSolve (Afn x₀) (-(Bw * Bwᵀ))
    HasFDerivAt
      (fun x ↦ (Bwᵀ * lyapunovRightSolve (Afn x)ᵀ (-Qfn x) * Bw).trace)
      ((traceSandwichCLM N r n Bw).comp
        (fderiv ℝ (fun x ↦ lyapunovRightSolve (Afn x)ᵀ (-Qfn x)) x₀))
      x₀ ∧
    ∀ v : E,
      (Bwᵀ * fderiv ℝ (fun x ↦ lyapunovRightSolve (Afn x)ᵀ (-Qfn x)) x₀ v * Bw).trace =
        (((dA v)ᵀ * P₀ + P₀ * dA v + dQ v) * L₀).trace := by
  intro P₀ L₀
  have hM : DifferentiableAt ℝ (fun x ↦ (Afn x)ᵀ) x₀ :=
    (hasFDerivAt_transpose hA).differentiableAt
  have hneg : HasFDerivAt (fun x ↦ -Qfn x) (-dQ) x₀ := hQ.neg
  have hnegQ : DifferentiableAt ℝ (fun x ↦ -Qfn x) x₀ :=
    hneg.differentiableAt
  have hSol : DifferentiableAt ℝ (fun x ↦ lyapunovRightSolve (Afn x)ᵀ (-Qfn x)) x₀ := by
    change DifferentiableAt ℝ
      ((fun p : Matrix (DiscIdx N n) (DiscIdx N n) ℝ ×
          Matrix (DiscIdx N n) (DiscIdx N n) ℝ ↦ lyapunovRightSolve p.1 p.2) ∘
        fun x ↦ ((Afn x)ᵀ, -Qfn x)) x₀
    exact (differentiableAt_lyapunovRightSolve hAhurw.transpose).comp x₀ (hM.prodMk hnegQ)
  refine ⟨(traceSandwichCLM N r n Bw).hasFDerivAt.comp x₀ hSol.hasFDerivAt, fun v ↦ ?_⟩
  have hfd :
      fderiv ℝ (fun x ↦ lyapunovRightSolve (Afn x)ᵀ (-Qfn x)) x₀ v =
        lyapunovRightSolve (Afn x₀)ᵀ
          (-(dQ v) - ((dA v)ᵀ * P₀ + P₀ * dA v)) := by
    have hfd_raw := fderiv_lyapunovRightSolve_comp_apply hM hnegQ hAhurw.transpose v
    have hfd_M : fderiv ℝ (fun x ↦ (Afn x)ᵀ) x₀ v = (dA v)ᵀ := by
      rw [(hasFDerivAt_transpose hA).fderiv]
      rfl
    have hfd_Q : fderiv ℝ (fun x ↦ -Qfn x) x₀ v = -(dQ v) := by
      rw [hneg.fderiv]
      rfl
    rw [hfd_M, hfd_Q, Matrix.transpose_transpose] at hfd_raw
    exact hfd_raw
  set dP := fderiv ℝ (fun x ↦ lyapunovRightSolve (Afn x)ᵀ (-Qfn x)) x₀ v
  have hdP_eq :
      (Afn x₀)ᵀ * dP + dP * Afn x₀ = -(dQ v + ((dA v)ᵀ * P₀ + P₀ * dA v)) := by
    have hsolve := mul_lyapunovRightSolve_add_of_isHurwitz hAhurw.transpose
      (-(dQ v) - ((dA v)ᵀ * P₀ + P₀ * dA v))
    rw [← hfd, Matrix.transpose_transpose] at hsolve
    rw [hsolve]
    abel
  have hL_eq : Afn x₀ * L₀ + L₀ * (Afn x₀)ᵀ = -(Bw * Bwᵀ) :=
    mul_lyapunovRightSolve_add_of_isHurwitz hAhurw (-(Bw * Bwᵀ))
  have hBw_eq : Bw * Bwᵀ = -(Afn x₀ * L₀ + L₀ * (Afn x₀)ᵀ) := by
    rw [hL_eq, neg_neg]
  calc (Bwᵀ * dP * Bw).trace
      = (dP * (Bw * Bwᵀ)).trace := by
          rw [Matrix.mul_assoc Bwᵀ dP Bw, Matrix.trace_mul_comm Bwᵀ (dP * Bw),
            ← Matrix.mul_assoc dP Bw Bwᵀ]
    _ = -(dP * (Afn x₀ * L₀ + L₀ * (Afn x₀)ᵀ)).trace := by
          rw [hBw_eq, Matrix.mul_neg, Matrix.trace_neg]
    _ = -(((Afn x₀)ᵀ * dP + dP * Afn x₀) * L₀).trace := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add]
          have ht : (dP * (L₀ * (Afn x₀)ᵀ)).trace = (((Afn x₀)ᵀ * dP) * L₀).trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
          rw [← Matrix.mul_assoc, ht, add_comm]
    _ = -(-(dQ v + ((dA v)ᵀ * P₀ + P₀ * dA v)) * L₀).trace := by rw [hdP_eq]
    _ = (((dA v)ᵀ * P₀ + P₀ * dA v + dQ v) * L₀).trace := by
          rw [Matrix.neg_mul, Matrix.trace_neg, neg_neg, add_comm]

/-- Derivative conversion along a curve `Cfn` representing `\tilde{C}(x)` into
`2 \mathrm{Tr}((dC v)^T G L)`. -/
theorem hasFDerivAt_h2Cost_of_tildeC
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N n m r ncn : ℕ} [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    {Cfn : E → Matrix (Fin m) (DiscIdx N n) ℝ}
    {dC : E →L[ℝ] Matrix (Fin m) (DiscIdx N n) ℝ}
    {K : Matrix (Fin m) (Fin n) ℝ} {tauO c : ℝ} {x₀ : E}
    (hC : HasFDerivAt Cfn dC x₀)
    (hC_eq : Cfn x₀ = tildeC (N := N) T K c)
    (hAcl : (closedLoopMat (N := N) plant T K tauO c).IsHurwitzStable) :
    let G := gradientG (N := N) wts T K tauO c
    let L := lyapunovL (N := N) plant T K tauO c
    HasFDerivAt
      (fun x ↦ ((scriptBw N plant.Bw)ᵀ *
        lyapunovRightSolve (tildeA N plant.A tauO - scriptB N plant.B * Cfn x)ᵀ
          (-(tildeQ N wts.Q + (Cfn x)ᵀ * wts.R * Cfn x)) *
        scriptBw N plant.Bw).trace)
      ((traceSandwichCLM N r n (scriptBw N plant.Bw)).comp
        (fderiv ℝ (fun x ↦ lyapunovRightSolve
          (tildeA N plant.A tauO - scriptB N plant.B * Cfn x)ᵀ
          (-(tildeQ N wts.Q + (Cfn x)ᵀ * wts.R * Cfn x))) x₀))
      x₀ ∧
    ∀ v : E,
      ((traceSandwichCLM N r n (scriptBw N plant.Bw)).comp
        (fderiv ℝ (fun x ↦ lyapunovRightSolve
          (tildeA N plant.A tauO - scriptB N plant.B * Cfn x)ᵀ
          (-(tildeQ N wts.Q + (Cfn x)ᵀ * wts.R * Cfn x))) x₀)) v =
        2 * ((dC v)ᵀ * G * L).trace := by
  intro G L
  let Afn : E → Matrix (DiscIdx N n) (DiscIdx N n) ℝ :=
    fun x ↦ tildeA N plant.A tauO - scriptB N plant.B * Cfn x
  let Qfn : E → Matrix (DiscIdx N n) (DiscIdx N n) ℝ :=
    fun x ↦ tildeQ N wts.Q + (Cfn x)ᵀ * wts.R * Cfn x
  have hBC : HasFDerivAt (fun x ↦ scriptB N plant.B * Cfn x)
      ((mulLeftCLM (scriptB N plant.B)).comp dC) x₀ := by
    simpa [Function.comp_def, mulLeftCLM_apply] using
      (mulLeftCLM (scriptB N plant.B)).hasFDerivAt.comp x₀ hC
  have hA : HasFDerivAt Afn (-((mulLeftCLM (scriptB N plant.B)).comp dC)) x₀ := by
    simpa [Afn, sub_eq_add_neg] using hBC.neg.const_add (tildeA N plant.A tauO)
  have hC_t : HasFDerivAt (fun x ↦ (Cfn x)ᵀ * wts.R)
      ((mulRightCLM wts.R).comp ((transposeCLM _ _).comp dC)) x₀ := by
    simpa [Function.comp_def, mulRightCLM_apply] using
      (mulRightCLM (α := DiscIdx N n) wts.R).hasFDerivAt.comp x₀ (hasFDerivAt_transpose hC)
  have hQ_raw : HasFDerivAt (fun x ↦ (Cfn x)ᵀ * wts.R * Cfn x)
      ((mulLeftCLM ((Cfn x₀)ᵀ * wts.R)).comp dC +
        (mulRightCLM (Cfn x₀)).comp ((mulRightCLM wts.R).comp ((transposeCLM _ _).comp dC))) x₀ :=
    hasFDerivAt_matMul hC_t hC
  have hQ := hQ_raw.const_add (tildeQ N wts.Q)
  have hA_eq : Afn x₀ = closedLoopMat (N := N) plant T K tauO c := by
    rw [show Afn x₀ = tildeA N plant.A tauO - scriptB N plant.B * Cfn x₀ from rfl, hC_eq]
    rfl
  have hQ_eq : Qfn x₀ = closedLoopOutputGram (N := N) wts T K c := by
    rw [show Qfn x₀ = tildeQ N wts.Q + (Cfn x₀)ᵀ * wts.R * Cfn x₀ from rfl, hC_eq]
    rfl
  have hAhurw : (Afn x₀).IsHurwitzStable := by
    rw [hA_eq]
    exact hAcl
  obtain ⟨hf, hderiv⟩ := hasFDerivAt_trace_lyapunovRightSolve_comp hA hQ hAhurw
    (scriptBw N plant.Bw)
  refine ⟨hf, fun v ↦ ?_⟩
  change ((scriptBw N plant.Bw)ᵀ * fderiv ℝ (fun x ↦ lyapunovRightSolve (Afn x)ᵀ (-Qfn x)) x₀ v *
    scriptBw N plant.Bw).trace = _
  rw [hderiv v]
  have hP0 : lyapunovRightSolve (Afn x₀)ᵀ (-Qfn x₀) = lyapunovP (N := N) wts T K tauO c := by
    rw [hA_eq, hQ_eq]
    exact (lyapunovP_eq_solve wts T hAcl).symm
  have hL0 :
      lyapunovRightSolve (Afn x₀) (-(scriptBw N plant.Bw * (scriptBw N plant.Bw)ᵀ)) = L := by
    rw [hA_eq]
    exact (lyapunovL_eq_solve plant T hAcl).symm
  rw [hP0, hL0]
  set P := lyapunovP (N := N) wts T K tauO c
  have hPsymm : Pᵀ = P := (lyapunovP_spec wts T hAcl).2.1.eq
  have hRsymm : wts.Rᵀ = wts.R := wts.R_posDef.isHermitian.isSymm.eq
  have hLsymm : L.IsSymm := (lyapunovL_spec plant T hAcl).2.1
  have hG_t : Gᵀ = (tildeC (N := N) T K c)ᵀ * wts.R - P * scriptB N plant.B := by
    simp only [G, gradientG_def, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_transpose, hRsymm]
    rw [show (lyapunovP (N := N) wts T K tauO c)ᵀ = P from hPsymm]
  have hid :
      (-((mulLeftCLM (scriptB N plant.B) (dC v)))ᵀ * P +
          P * -(mulLeftCLM (scriptB N plant.B) (dC v)) +
          (mulLeftCLM ((Cfn x₀)ᵀ * wts.R) (dC v) +
            mulRightCLM (Cfn x₀) (mulRightCLM wts.R (transposeCLM _ _ (dC v))))) =
        (dC v)ᵀ * G + Gᵀ * dC v := by
    simp only [mulLeftCLM, mulRightCLM, transposeCLM,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk, hC_eq]
    rw [Matrix.transpose_mul, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc P (scriptB N plant.B) (dC v), hG_t]
    dsimp only [G]
    rw [gradientG_def]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have hgoal :
      ((((-((mulLeftCLM (scriptB N plant.B)).comp dC) v)ᵀ * P +
            P * (-((mulLeftCLM (scriptB N plant.B)).comp dC) v) +
            ((mulLeftCLM ((Cfn x₀)ᵀ * wts.R)).comp dC +
              (mulRightCLM (Cfn x₀)).comp
                ((mulRightCLM wts.R).comp ((transposeCLM _ _).comp dC))) v)) * L).trace =
        2 * ((dC v)ᵀ * G * L).trace := by
    change ((-((mulLeftCLM (scriptB N plant.B) (dC v)))ᵀ * P +
        P * -(mulLeftCLM (scriptB N plant.B) (dC v)) +
        (mulLeftCLM ((Cfn x₀)ᵀ * wts.R) (dC v) +
          mulRightCLM (Cfn x₀) (mulRightCLM wts.R (transposeCLM _ _ (dC v))))) * L).trace = _
    rw [hid, Matrix.add_mul]
    exact trace_transpose_mul_add_right_symm (dC v) G hLsymm
  exact hgoal

/-- Joint differentiability of `h2Cost` on `InStabilitySetOpen` in the Euclidean product
`EuclideanSpace ℝ (Fin m × Fin n) × ℝ × ℝ`. -/
theorem hasFDerivAt_euclid_h2Cost
    {N n m r ncn : ℕ} (hN : 2 ≤ N) [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    {p₀ : EuclideanSpace ℝ (Fin m × Fin n) × ℝ × ℝ}
    (hp₀ : InStabilitySetOpen (N := N) plant T (euclidToMat m n p₀.1, p₀.2.1, p₀.2.2)) :
    DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin m × Fin n) × ℝ × ℝ ↦
        h2Cost (N := N) wts T (euclidToMat m n q.1) q.2.1 q.2.2)
      p₀ := by
  let KCLM : (EuclideanSpace ℝ (Fin m × Fin n) × ℝ × ℝ) →L[ℝ] Matrix (Fin m) (Fin n) ℝ :=
    ({ toFun := fun q ↦ euclidToMat m n q.1
       map_add' := fun _ _ ↦ map_add _ _ _
       map_smul' := fun _ _ ↦ map_smul _ _ _ } :
      (EuclideanSpace ℝ (Fin m × Fin n) × ℝ × ℝ) →ₗ[ℝ]
        Matrix (Fin m) (Fin n) ℝ).toContinuousLinearMap
  let interCLM : Matrix (Fin m) (Fin n) ℝ →L[ℝ] Matrix (Fin m) (Fin n) ℝ :=
    ({ toFun := fun K ↦ gainInter T K
       map_add' := fun A B ↦ by ext i j; simp [gainInter_def]; ring
       map_smul' := fun c A ↦ by ext i j; simp [gainInter_def]; ring } :
      Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ).toContinuousLinearMap
  let intraCLM : Matrix (Fin m) (Fin n) ℝ →L[ℝ] Matrix (Fin m) (Fin n) ℝ :=
    ({ toFun := fun K ↦ gainIntra T K
       map_add' := fun A B ↦ by ext i j; simp [gainIntra_def]; ring
       map_smul' := fun c A ↦ by ext i j; simp [gainIntra_def]; ring } :
      Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℝ).toContinuousLinearMap
  have hKdiff : DifferentiableAt ℝ (fun q ↦ euclidToMat m n q.1) p₀ := KCLM.differentiableAt
  have htaudiff : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin m × Fin n) × ℝ × ℝ ↦ q.2.1)
      p₀ := differentiableAt_snd.fst
  have hcdiff : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin m × Fin n) × ℝ × ℝ ↦ q.2.2)
      p₀ := differentiableAt_snd.snd
  have hnd : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin m × Fin n) × ℝ × ℝ ↦
      ndMat N n q.2.2) p₀ :=
    DifferentiableAt.comp (g := ndMat N n) p₀
      (hasDerivAt_ndMat N n p₀.2.2).differentiableAt hcdiff
  have htildeC : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin m × Fin n) × ℝ × ℝ ↦
      tildeC (N := N) T (euclidToMat m n q.1) q.2.2) p₀ := by
    have h1 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin m × Fin n) × ℝ × ℝ ↦
        gainInter T (euclidToMat m n q.1) * (ndMat N n q.2.2)ᵀ) p₀ := by
      simpa [Function.comp_def, interCLM] using
        (hasFDerivAt_matMul (interCLM.hasFDerivAt.comp p₀ hKdiff.hasFDerivAt)
          (hasFDerivAt_transpose hnd.hasFDerivAt)).differentiableAt
    have h2 : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin m × Fin n) × ℝ × ℝ ↦
        gainIntra T (euclidToMat m n q.1) * (noMat N n)ᵀ) p₀ := by
      simpa [Function.comp_def, intraCLM] using
        (mulRightCLM (noMat N n)ᵀ).differentiableAt.comp p₀
          (intraCLM.differentiableAt.comp p₀ hKdiff)
    exact h1.add h2
  let Afn : (EuclideanSpace ℝ (Fin m × Fin n) × ℝ × ℝ) →
      Matrix (DiscIdx N n) (DiscIdx N n) ℝ :=
    fun q ↦ (q.2.1)⁻¹ • lambdaMat N n + barA N plant.A -
      scriptB N plant.B * tildeC (N := N) T (euclidToMat m n q.1) q.2.2
  let Qfn : (EuclideanSpace ℝ (Fin m × Fin n) × ℝ × ℝ) →
      Matrix (DiscIdx N n) (DiscIdx N n) ℝ :=
    fun q ↦ closedLoopOutputGram (N := N) wts T (euclidToMat m n q.1) q.2.2
  have hinv_tau : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin m × Fin n) × ℝ × ℝ ↦
      (q.2.1)⁻¹) p₀ := by
    convert! htaudiff.fun_inv (ne_of_gt hp₀.1)
  have hBC_diff : DifferentiableAt ℝ
      (fun q : EuclideanSpace ℝ (Fin m × Fin n) × ℝ × ℝ ↦
        scriptB N plant.B * tildeC (N := N) T (euclidToMat m n q.1) q.2.2) p₀ := by
    simpa [Function.comp_def] using
      (mulLeftCLM (scriptB N plant.B)).differentiableAt.comp p₀ htildeC
  have hAfn : DifferentiableAt ℝ Afn p₀ :=
    ((hinv_tau.smul_const (lambdaMat N n)).add_const (barA N plant.A)).sub hBC_diff
  have hQfn : DifferentiableAt ℝ Qfn p₀ := by
    have hC_t : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin m × Fin n) × ℝ × ℝ ↦
        (tildeC (N := N) T (euclidToMat m n q.1) q.2.2)ᵀ * wts.R)
        ((mulRightCLM wts.R).comp
          ((transposeCLM _ _).comp (fderiv ℝ (fun q ↦
            tildeC (N := N) T (euclidToMat m n q.1) q.2.2) p₀))) p₀ := by
      simpa [Function.comp_def] using
        (mulRightCLM (α := DiscIdx N n) wts.R).hasFDerivAt.comp p₀
          (hasFDerivAt_transpose htildeC.hasFDerivAt)
    have hCmul : DifferentiableAt ℝ (fun q ↦ (tildeC (N := N) T (euclidToMat m n q.1) q.2.2)ᵀ *
        wts.R * tildeC (N := N) T (euclidToMat m n q.1) q.2.2) p₀ :=
      (hasFDerivAt_matMul hC_t htildeC.hasFDerivAt).differentiableAt
    exact hCmul.const_add (tildeQ N wts.Q)
  have hAcl_eq :
      Afn p₀ = closedLoopMat (N := N) plant T (euclidToMat m n p₀.1) p₀.2.1 p₀.2.2 := by
    simpa [Afn, one_div] using
      (closedLoopMat_eq_lemma1 hN plant T (euclidToMat m n p₀.1) (ne_of_gt hp₀.1) p₀.2.2).symm
  have hAhurw : (Afn p₀).IsHurwitzStable := by
    rw [hAcl_eq]
    exact hp₀.2
  have hmaster := (hasFDerivAt_trace_lyapunovRightSolve_comp hAfn.hasFDerivAt hQfn.hasFDerivAt
    hAhurw (scriptBw N plant.Bw)).1.differentiableAt
  have hopen : IsOpen {q : EuclideanSpace ℝ (Fin m × Fin n) × ℝ × ℝ |
      InStabilitySetOpen (N := N) plant T (euclidToMat m n q.1, q.2.1, q.2.2)} := by
    have hcont : Continuous (fun q : EuclideanSpace ℝ (Fin m × Fin n) × ℝ × ℝ ↦
        (euclidToMat m n q.1, q.2.1, q.2.2)) :=
      KCLM.continuous.prodMk (continuous_fst.comp continuous_snd |>.prodMk
        (continuous_snd.comp continuous_snd))
    exact (isOpen_inStabilitySetOpen hN plant T).preimage hcont
  have hev :
      (fun q : EuclideanSpace ℝ (Fin m × Fin n) × ℝ × ℝ ↦
        h2Cost (N := N) wts T (euclidToMat m n q.1) q.2.1 q.2.2) =ᶠ[𝓝 p₀]
      (fun q ↦ ((scriptBw N plant.Bw)ᵀ * lyapunovRightSolve (Afn q)ᵀ (-Qfn q) *
        scriptBw N plant.Bw).trace) := by
    filter_upwards [hopen.mem_nhds hp₀] with q hq
    have hAq : Afn q = closedLoopMat (N := N) plant T (euclidToMat m n q.1) q.2.1 q.2.2 := by
      simpa [Afn, one_div] using
        (closedLoopMat_eq_lemma1 hN plant T (euclidToMat m n q.1) (ne_of_gt hq.1) q.2.2).symm
    have hP : lyapunovP (N := N) wts T (euclidToMat m n q.1) q.2.1 q.2.2 =
        lyapunovRightSolve (Afn q)ᵀ (-Qfn q) := by
      rw [hAq]
      exact lyapunovP_eq_solve wts T hq.2
    change ((scriptBw N plant.Bw)ᵀ *
      lyapunovP (N := N) wts T (euclidToMat m n q.1) q.2.1 q.2.2 *
      scriptBw N plant.Bw).trace = _
    rw [hP]
  exact hev.differentiableAt_iff.mpr hmaster

/-- Joint differentiability of `h2Cost` on `InStabilitySetOpen` under
`Matrix.Norms.L2Operator`. -/
theorem differentiableAt_h2Cost_l2Op {N n m r ncn : ℕ} (hN : 2 ≤ N) [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    {p : Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ}
    (hp : InStabilitySetOpen (N := N) plant T p) :
    DifferentiableAt ℝ
      (fun q : Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ ↦ h2Cost (N := N) wts T q.1 q.2.1 q.2.2)
      p := by
  let toEuclid : Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ →L[ℝ]
      EuclideanSpace ℝ (Fin m × Fin n) × ℝ × ℝ :=
    ({ toFun := fun q ↦ ((euclidToMat m n).symm q.1, q.2)
       map_add' := fun _ _ ↦ by simp
       map_smul' := fun _ _ ↦ by simp } :
      Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ →ₗ[ℝ]
        EuclideanSpace ℝ (Fin m × Fin n) × ℝ × ℝ).toContinuousLinearMap
  have heq :
      (fun q : Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ ↦ h2Cost (N := N) wts T q.1 q.2.1 q.2.2) =
      (fun q : EuclideanSpace ℝ (Fin m × Fin n) × ℝ × ℝ ↦
        h2Cost (N := N) wts T (euclidToMat m n q.1) q.2.1 q.2.2) ∘ toEuclid := by
    ext q
    simp [toEuclid]
  rw [heq]
  have hp' : InStabilitySetOpen (N := N) plant T
      (euclidToMat m n (toEuclid p).1, (toEuclid p).2.1, (toEuclid p).2.2) := by
    simpa [toEuclid] using hp
  exact (hasFDerivAt_euclid_h2Cost hN wts T hp').comp p toEuclid.differentiableAt

/-- Joint differentiability of `h2Cost` on `{p | InStabilitySetOpen plant T p}` under
`Matrix.Norms.L2Operator`. -/
theorem differentiableOn_h2Cost_l2Op {N n m r ncn : ℕ} (hN : 2 ≤ N) [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn) :
    DifferentiableOn ℝ
      (fun q : Matrix (Fin m) (Fin n) ℝ × ℝ × ℝ ↦ h2Cost (N := N) wts T q.1 q.2.1 q.2.2)
      {p | InStabilitySetOpen (N := N) plant T p} :=
  fun _ hp ↦ (differentiableAt_h2Cost_l2Op hN wts T hp).differentiableWithinAt

end L2OpCalculus

end Papers.arxiv_2102_02403
