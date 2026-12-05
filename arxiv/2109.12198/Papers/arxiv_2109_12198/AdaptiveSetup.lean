module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Lekang, Andrew Lamperski,
   "Wasserstein Contraction Bounds on Closed Convex Domains with Applications to Stochastic
   Adaptive Control", arXiv:2109.12198, https://arxiv.org/abs/2109.12198. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.PositiveLyapunov.Basic
public import PaperLib.Analysis.Matrix.PositiveLyapunov.Symmetric
public import PaperLib.Analysis.ODE.Contraction
public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Analysis.ODE.RouthHurwitz
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2109_12198.Defs
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Adaptive Regulation Setup, Weighted State Geometry, and Foster–Lyapunov Bound

Formalizes the stochastic MRAC setup, reshaping `S`, weighted state geometry, Hurwitz Lyapunov
equation, update law `R(z)`, Itô drift cancellation, and Foster–Lyapunov `(C, λ)` parameters
from `control.tex:1–184` of Lekang and Lamperski (`arXiv:2109.12198v1`).

## Main declarations

* Plant & matching: `blockTheta`, `lambdaFeature`,
  `adaptiveControlInput`, `plantDrift`, `matchingResidual`, `closedLoopDriftX`,
  `adaptive_plant_matching_theta_eq`, `adaptive_plant_matching_eq`.
* Reshaping, Frobenius inner product & trace: `reshapeEquiv`,
  `dotProduct_eq_frobenius_inner_reshapeEquiv`, `dotProduct_eq_trace_mul_reshape`,
  `frobenius_norm_reshapeEquiv`, `dotProduct_transpose_mulVec_eq_trace`,
  `dotProduct_mul_mulVec_transpose_eq_trace`.
* Weighted joint state & normal cone: `blockWeightMatrix`,
  `posDef_blockWeightMatrix`, `jointStateSplit`, `jointStateMk`, `inner_jointStateMk`,
  `norm_sq_jointStateMk`, `jointConstraintSet`, `mem_normalCone_jointConstraintSet_iff`,
  `mem_normalCone_jointConstraintSet_dotProduct_iff`.
* Hurwitz Lyapunov equation: `existsUnique_posDef_lyapunov`.
* Lyapunov, update & Foster–Lyapunov:
  `adaptiveLyapunov`, `adaptiveUpdate`, `adaptiveDrift`, `adaptiveLyapunov_ito_drift`,
  `adaptiveLyapunov_normalCone_nonpos`, `adaptiveLyapunov_ito_generator_le`, `adaptiveLyapunovLam`,
  `adaptiveLyapunovConst`, `adaptiveLyapunov_foster_bound`.

## Formalization Notes

None (`control.tex:1–184` is algebraically sound).
-/

public section

noncomputable section

namespace Papers.arxiv_2109_12198

open Filter Matrix Optimization Set
open scoped InnerProductSpace Matrix

private lemma dotProduct_self_nn {ι : Type*} [Fintype ι] (v : ι → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma dotProduct_self_gt_zero {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact lt_of_lt_of_le (mul_self_pos.mpr hi)
    (Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i))

/-! ### 1. Plant Dynamics, Parameter Blocks, and Matching Assumption -/

section PlantMatching

variable {n N L ell : ℕ}

/-- Block-stacked parameter matrix `[-Kᵀ; Ω]` of size `(n + N) × ℓ`. -/
def blockTheta (K : Matrix (Fin ell) (Fin n) ℝ) (Omega : Matrix (Fin N) (Fin ell) ℝ) :
    Matrix (Fin (n + N)) (Fin ell) ℝ :=
  Matrix.of fun i j ↦ Fin.addCases (fun i₁ ↦ -(Kᵀ) i₁ j) (fun i₂ ↦ Omega i₂ j) i
theorem blockTheta_def (K : Matrix (Fin ell) (Fin n) ℝ) (Omega : Matrix (Fin N) (Fin ell) ℝ) :
    blockTheta K Omega =
      Matrix.of fun i j ↦ Fin.addCases (fun i₁ ↦ -(Kᵀ) i₁ j) (fun i₂ ↦ Omega i₂ j) i := by rfl
@[simp, grind =] theorem blockTheta_castAdd (K : Matrix (Fin ell) (Fin n) ℝ)
    (Omega : Matrix (Fin N) (Fin ell) ℝ) (i : Fin n) (j : Fin ell) :
    blockTheta K Omega (Fin.castAdd N i) j = -K j i := by simp [blockTheta_def]
@[simp, grind =] theorem blockTheta_natAdd (K : Matrix (Fin ell) (Fin n) ℝ)
    (Omega : Matrix (Fin N) (Fin ell) ℝ) (i : Fin N) (j : Fin ell) :
    blockTheta K Omega (Fin.natAdd n i) j = Omega i j := by simp [blockTheta_def]

/-- Augmented regressor vector `Λ(x) = [x; Ψ(x)]` in `Fin (n + N) → ℝ`. -/
def lambdaFeature (Psi : (Fin n → ℝ) → Fin N → ℝ) (x : Fin n → ℝ) : Fin (n + N) → ℝ :=
  Fin.addCases x (Psi x)
theorem lambdaFeature_def (Psi : (Fin n → ℝ) → Fin N → ℝ) (x : Fin n → ℝ) :
    lambdaFeature Psi x = Fin.addCases x (Psi x) := by rfl
@[simp, grind =] theorem lambdaFeature_castAdd (Psi : (Fin n → ℝ) → Fin N → ℝ) (x : Fin n → ℝ)
    (i : Fin n) : lambdaFeature Psi x (Fin.castAdd N i) = x i := by simp [lambdaFeature_def]
@[simp, grind =] theorem lambdaFeature_natAdd (Psi : (Fin n → ℝ) → Fin N → ℝ) (x : Fin n → ℝ)
    (i : Fin N) : lambdaFeature Psi x (Fin.natAdd n i) = Psi x i := by simp [lambdaFeature_def]

/-- Adaptive state-and-feature feedback control law `u = K̂ x - Ω̂ᵀ Ψ(x)`. -/
def adaptiveControlInput (Khat : Matrix (Fin ell) (Fin n) ℝ) (Omegahat : Matrix (Fin N) (Fin ell) ℝ)
    (Psi : (Fin n → ℝ) → Fin N → ℝ) (x : Fin n → ℝ) : Fin ell → ℝ :=
  Khat *ᵥ x - Omegahatᵀ *ᵥ Psi x
theorem adaptiveControlInput_def (Khat : Matrix (Fin ell) (Fin n) ℝ)
    (Omegahat : Matrix (Fin N) (Fin ell) ℝ) (Psi : (Fin n → ℝ) → Fin N → ℝ) (x : Fin n → ℝ) :
    adaptiveControlInput Khat Omegahat Psi x = Khat *ᵥ x - Omegahatᵀ *ᵥ Psi x := by rfl

/-- Open-loop plant drift `Ā x + B (Ω̄ᵀ Ψ(x) + u)`. -/
def plantDrift (Abar : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin ell) ℝ)
    (Omegabar : Matrix (Fin N) (Fin ell) ℝ) (Psi : (Fin n → ℝ) → Fin N → ℝ)
    (x : Fin n → ℝ) (u : Fin ell → ℝ) : Fin n → ℝ := Abar *ᵥ x + B *ᵥ (Omegabarᵀ *ᵥ Psi x + u)
theorem plantDrift_def (Abar : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin ell) ℝ)
    (Omegabar : Matrix (Fin N) (Fin ell) ℝ) (Psi : (Fin n → ℝ) → Fin N → ℝ)
    (x : Fin n → ℝ) (u : Fin ell → ℝ) :
    plantDrift Abar B Omegabar Psi x u = Abar *ᵥ x + B *ᵥ (Omegabarᵀ *ᵥ Psi x + u) := by rfl

/-- Matching residual `Ā + B K̄ - A`. -/
def matchingResidual (Abar A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin ell) ℝ)
    (Kbar : Matrix (Fin ell) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ := Abar + B * Kbar - A
theorem matchingResidual_def (Abar A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin ell) ℝ)
    (Kbar : Matrix (Fin ell) (Fin n) ℝ) :
    matchingResidual Abar A B Kbar = Abar + B * Kbar - A := by rfl
@[simp, grind =] theorem matchingResidual_eq_zero_iff (Abar A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin ell) ℝ) (Kbar : Matrix (Fin ell) (Fin n) ℝ) :
    matchingResidual Abar A B Kbar = 0 ↔ Abar + B * Kbar = A := sub_eq_zero

/-- Closed-loop state drift `A x + B (Θ̄ - Θ)ᵀ Λ(x)` for general feature dimension `L`. -/
def closedLoopDriftX (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin ell) ℝ)
    (Λ : (Fin n → ℝ) → Fin L → ℝ) (ThetaBar Theta : Matrix (Fin L) (Fin ell) ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ := A *ᵥ x + B *ᵥ ((ThetaBar - Theta)ᵀ *ᵥ Λ x)
theorem closedLoopDriftX_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin ell) ℝ)
    (Λ : (Fin n → ℝ) → Fin L → ℝ) (ThetaBar Theta : Matrix (Fin L) (Fin ell) ℝ)
    (x : Fin n → ℝ) :
    closedLoopDriftX A B Λ ThetaBar Theta x = A *ᵥ x + B *ᵥ ((ThetaBar - Theta)ᵀ *ᵥ Λ x) := by rfl

/-- Action of `(blockTheta K Omega)ᵀ` on `lambdaFeature Psi x`. -/
theorem blockTheta_transpose_mulVec_lambdaFeature (K : Matrix (Fin ell) (Fin n) ℝ)
    (Omega : Matrix (Fin N) (Fin ell) ℝ) (Psi : (Fin n → ℝ) → Fin N → ℝ) (x : Fin n → ℝ) :
    (blockTheta K Omega)ᵀ *ᵥ lambdaFeature Psi x = -(K *ᵥ x) + Omegaᵀ *ᵥ Psi x := by
  ext j; simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.add_apply, Pi.neg_apply,
    Fin.sum_univ_add, blockTheta_castAdd, blockTheta_natAdd, lambdaFeature_castAdd,
    lambdaFeature_natAdd, neg_mul, Finset.sum_neg_distrib]

/-- Adaptive input expressed via the stacked block parameter matrix. -/
theorem adaptiveControlInput_eq_neg_blockTheta (Khat : Matrix (Fin ell) (Fin n) ℝ)
    (Omegahat : Matrix (Fin N) (Fin ell) ℝ) (Psi : (Fin n → ℝ) → Fin N → ℝ) (x : Fin n → ℝ) :
    adaptiveControlInput Khat Omegahat Psi x =
      -((blockTheta Khat Omegahat)ᵀ *ᵥ lambdaFeature Psi x) := by
  rw [adaptiveControlInput_def, blockTheta_transpose_mulVec_lambdaFeature]; abel

/-- **Matching reformulation for general `Θ`**: under `Ā + B K̄ = A`, plugging
`u = -(Θᵀ Λ(x))` into `plantDrift` yields `A x + B (Θ̄ - Θ)ᵀ Λ(x)`. -/
theorem adaptive_plant_matching_theta_eq {Abar A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin ell) ℝ} {Kbar : Matrix (Fin ell) (Fin n) ℝ}
    (Omegabar : Matrix (Fin N) (Fin ell) ℝ) (Psi : (Fin n → ℝ) → Fin N → ℝ)
    (Theta : Matrix (Fin (n + N)) (Fin ell) ℝ) (x : Fin n → ℝ) (hmatch : Abar + B * Kbar = A) :
    plantDrift Abar B Omegabar Psi x (-(Thetaᵀ *ᵥ lambdaFeature Psi x)) =
      closedLoopDriftX A B (lambdaFeature Psi) (blockTheta Kbar Omegabar) Theta x := by
  have hAbar : Abar *ᵥ x = A *ᵥ x - B *ᵥ (Kbar *ᵥ x) := by
    rw [← hmatch, Matrix.add_mulVec, ← Matrix.mulVec_mulVec]; abel
  rw [plantDrift_def, hAbar, closedLoopDriftX_def, Matrix.transpose_sub, Matrix.sub_mulVec,
    blockTheta_transpose_mulVec_lambdaFeature]
  simp only [← sub_eq_add_neg, Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_neg]; abel

/-- **Adaptive plant matching identity**: under `Ā + B K̄ = A`, closing the plant with
`u = K̂ x - Ω̂ᵀ Ψ(x)` yields `A x + B (Θ̄ - Θ̂)ᵀ Λ(x)`. -/
theorem adaptive_plant_matching_eq {Abar A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin ell) ℝ} {Kbar Khat : Matrix (Fin ell) (Fin n) ℝ}
    (Omegabar Omegahat : Matrix (Fin N) (Fin ell) ℝ) (Psi : (Fin n → ℝ) → Fin N → ℝ)
    (x : Fin n → ℝ) (hmatch : Abar + B * Kbar = A) :
    plantDrift Abar B Omegabar Psi x (adaptiveControlInput Khat Omegahat Psi x) =
      closedLoopDriftX A B (lambdaFeature Psi) (blockTheta Kbar Omegabar)
        (blockTheta Khat Omegahat) x := by
  rw [adaptiveControlInput_eq_neg_blockTheta]
  exact adaptive_plant_matching_theta_eq Omegabar Psi (blockTheta Khat Omegahat) x hmatch

end PlantMatching

/-! ### 2. Matrix Reshaping `S`, Frobenius Norm, and Trace Identities -/

section ReshapingAndTrace

/-- Linear reshaping isomorphism `S : ℝ^{Lℓ} ≃ₗ[ℝ] ℝ^{L × ℓ}` (`S(v)_{i,j} = v_{i ℓ + j}`). -/
def reshapeEquiv (L ell : ℕ) : (Fin (L * ell) → ℝ) ≃ₗ[ℝ] Matrix (Fin L) (Fin ell) ℝ where
  toFun v := Matrix.of fun i j ↦ v (finProdFinEquiv (i, j))
  invFun M k := M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv v := by ext k; exact congrArg v (finProdFinEquiv.apply_symm_apply k)
  right_inv M := by ext i j; simp [finProdFinEquiv.symm_apply_apply]

@[simp, grind =] theorem reshapeEquiv_apply (L ell : ℕ) (v : Fin (L * ell) → ℝ)
    (i : Fin L) (j : Fin ell) : reshapeEquiv L ell v i j = v (finProdFinEquiv (i, j)) := by rfl
@[simp, grind =] theorem reshapeEquiv_symm_apply (L ell : ℕ) (M : Matrix (Fin L) (Fin ell) ℝ)
    (k : Fin (L * ell)) : (reshapeEquiv L ell).symm M k =
      M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by rfl
theorem reshapeEquiv_apply_val (L ell : ℕ) (v : Fin (L * ell) → ℝ) (i : Fin L) (j : Fin ell)
    (h : (i : ℕ) * ell + (j : ℕ) < L * ell := by nlinarith [i.isLt, j.isLt]) :
    reshapeEquiv L ell v i j = v ⟨(i : ℕ) * ell + (j : ℕ), h⟩ := by
  rw [reshapeEquiv_apply]; congr 1; ext; simp [finProdFinEquiv, Nat.add_comm, Nat.mul_comm]

section
open scoped Matrix.Norms.Frobenius

/-- Euclidean dot product equals the `TauCeti` Frobenius inner product under `reshapeEquiv`:
`u ⬝ᵥ v = ⟪S u, S v⟫_ℝ`. -/
theorem dotProduct_eq_frobenius_inner_reshapeEquiv (L ell : ℕ) (u v : Fin (L * ell) → ℝ) :
    u ⬝ᵥ v = ⟪reshapeEquiv L ell u, reshapeEquiv L ell v⟫_ℝ := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [reshapeEquiv_apply]
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp finProdFinEquiv (fun k ↦ u k * v k)).symm

/-- Euclidean inner product as matrix trace: `u ⬝ᵥ v = ((S u)ᵀ * S v).trace`. -/
theorem dotProduct_eq_trace_mul_reshape (L ell : ℕ) (u v : Fin (L * ell) → ℝ) :
    u ⬝ᵥ v = ((reshapeEquiv L ell u)ᵀ * reshapeEquiv L ell v).trace := by
  rw [dotProduct_eq_frobenius_inner_reshapeEquiv, Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial]

/-- The Frobenius norm of `reshapeEquiv L ell v` equals the Euclidean norm `‖WithLp.toLp 2 v‖`. -/
theorem frobenius_norm_reshapeEquiv (L ell : ℕ) (v : Fin (L * ell) → ℝ) :
    ‖reshapeEquiv L ell v‖ = ‖WithLp.toLp 2 v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [← real_inner_self_eq_norm_sq, ← dotProduct_eq_frobenius_inner_reshapeEquiv,
    EuclideanSpace.norm_sq_eq]
  simp [dotProduct, Real.norm_eq_abs, sq]

end

/-- Rank-one trace identity `a ⬝ᵥ (Mᵀ *ᵥ b) = (Mᵀ * of fun i j ↦ b i * a j).trace`. -/
theorem dotProduct_transpose_mulVec_eq_trace {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (M : Matrix ι₁ ι₂ ℝ) (a : ι₂ → ℝ) (b : ι₁ → ℝ) :
    a ⬝ᵥ (Mᵀ *ᵥ b) = (Mᵀ * Matrix.of (fun i j ↦ b i * a j)).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.mulVec, Matrix.of_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring

/-- Outer-product trace identity for the adaptive feedback cross term. -/
theorem dotProduct_mul_mulVec_transpose_eq_trace {n L ell : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin ell) ℝ) (Theta ThetaBar : Matrix (Fin L) (Fin ell) ℝ)
    (x : Fin n → ℝ) (lam : Fin L → ℝ) :
    x ⬝ᵥ ((P * B) *ᵥ ((Theta - ThetaBar)ᵀ *ᵥ lam)) =
      ((Theta - ThetaBar)ᵀ * (Matrix.vecMulVec lam x * P * B)).trace := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_transpose_mulVec_eq_trace]
  refine congrArg (fun M ↦ ((Theta - ThetaBar)ᵀ * M).trace) (Matrix.ext fun i j ↦ ?_)
  simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.mul_apply,
    Matrix.vecMulVec_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

end ReshapingAndTrace

/-! ### 3. Weighted Joint State Space and Normal-Cone Product Split -/

section WeightedJointState

/-- Block-diagonal state weight `Matrix.fromBlocks P 0 0 1` inducing `‖z‖² = xᵀ P x + θᵀ θ`. -/
def blockWeightMatrix {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ := Matrix.fromBlocks P 0 0 1
theorem blockWeightMatrix_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (m : ℕ) :
    blockWeightMatrix P m = Matrix.fromBlocks P 0 0 1 := by rfl

theorem isSymm_blockWeightMatrix {n : ℕ} (m : ℕ) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsSymm) :
    (blockWeightMatrix P m).IsSymm := by
  rw [Matrix.IsSymm, blockWeightMatrix_def, Matrix.fromBlocks_transpose]
  simp only [Matrix.transpose_zero, Matrix.transpose_one, hP.eq]

/-- Positive definiteness of `blockWeightMatrix P m` whenever `P.PosDef`. -/
theorem posDef_blockWeightMatrix {n : ℕ} (m : ℕ) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) :
    (blockWeightMatrix P m).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun z hz ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_blockWeightMatrix m hP.isHermitian.isSymm
  · have hquad : star z ⬝ᵥ (blockWeightMatrix P m *ᵥ z) =
        (z ∘ Sum.inl) ⬝ᵥ (P *ᵥ (z ∘ Sum.inl)) + (z ∘ Sum.inr) ⬝ᵥ (z ∘ Sum.inr) := by
      rw [star_trivial, blockWeightMatrix_def, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
      simp [Matrix.zero_mulVec]
    rw [hquad]
    by_cases hL : z ∘ Sum.inl = 0
    · have hR : z ∘ Sum.inr ≠ 0 := fun hR ↦ hz <| by
        ext (i | j); exacts [congrFun hL i, congrFun hR j]
      have h1 : 0 ≤ (z ∘ Sum.inl) ⬝ᵥ (P *ᵥ (z ∘ Sum.inl)) := by
        simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg (z ∘ Sum.inl)
      linarith [dotProduct_self_gt_zero hR]
    · have hpos : 0 < (z ∘ Sum.inl) ⬝ᵥ (P *ᵥ (z ∘ Sum.inl)) := by
        simpa only [star_trivial] using hP.dotProduct_mulVec_pos hL
      linarith [dotProduct_self_nn (z ∘ Sum.inr)]

instance instFactPosDefBlockWeightMatrix {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    [Fact P.PosDef] : Fact (blockWeightMatrix P m).PosDef := ⟨posDef_blockWeightMatrix m Fact.out⟩

/-- Linear equivalence splitting `Matrix.WeightedEuclidean (blockWeightMatrix P m)` into
`(Fin n → ℝ) × (Fin m → ℝ)`. -/
def jointStateSplit {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.WeightedEuclidean (blockWeightMatrix P m) ≃ₗ[ℝ] (Fin n → ℝ) × (Fin m → ℝ) where
  toFun z := (Matrix.ofWeightedEuclidean z ∘ Sum.inl, Matrix.ofWeightedEuclidean z ∘ Sum.inr)
  invFun p := Matrix.toWeightedEuclidean (Sum.elim p.1 p.2)
  map_add' _ _ := Prod.ext (by ext i; simp) (by ext j; simp)
  map_smul' _ _ := Prod.ext (by ext i; simp) (by ext j; simp)
  left_inv z := by apply Matrix.weightedEuclidean_ext_iff.mpr; ext (i | j) <;> simp
  right_inv p := by ext i <;> simp

/-- Construct a joint state in `Matrix.WeightedEuclidean (blockWeightMatrix P m)` from `(x, θ)`. -/
def jointStateMk {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (θ : Fin m → ℝ) :
    Matrix.WeightedEuclidean (blockWeightMatrix P m) := (jointStateSplit P).symm (x, θ)
theorem jointStateSplit_def {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (z : Matrix.WeightedEuclidean (blockWeightMatrix P m)) : jointStateSplit P z =
      (Matrix.ofWeightedEuclidean z ∘ Sum.inl, Matrix.ofWeightedEuclidean z ∘ Sum.inr) := by rfl
theorem jointStateMk_def {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) (θ : Fin m → ℝ) :
    jointStateMk P x θ = (jointStateSplit P).symm (x, θ) := by rfl
@[simp, grind =] theorem jointStateSplit_jointStateMk {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (θ : Fin m → ℝ) : jointStateSplit P (jointStateMk P x θ) = (x, θ) :=
  (jointStateSplit P).apply_symm_apply (x, θ)
@[simp, grind =] theorem jointStateMk_jointStateSplit {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (z : Matrix.WeightedEuclidean (blockWeightMatrix P m)) :
    jointStateMk P (jointStateSplit P z).1 (jointStateSplit P z).2 = z :=
  (jointStateSplit P).symm_apply_apply z
@[simp, grind =] theorem jointStateSplit_symm_apply {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (p : (Fin n → ℝ) × (Fin m → ℝ)) : (jointStateSplit P).symm p = jointStateMk P p.1 p.2 := by rfl
@[simp] theorem jointStateMk_zero {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    jointStateMk P (0 : Fin n → ℝ) (0 : Fin m → ℝ) = 0 := (jointStateSplit P).symm.map_zero
@[simp] theorem jointStateMk_add {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (x₁ x₂ : Fin n → ℝ)
    (θ₁ θ₂ : Fin m → ℝ) :
    jointStateMk P (x₁ + x₂) (θ₁ + θ₂) = jointStateMk P x₁ θ₁ + jointStateMk P x₂ θ₂ :=
  (jointStateSplit P).symm.map_add (x₁, θ₁) (x₂, θ₂)
@[simp] theorem jointStateMk_sub {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (x₁ x₂ : Fin n → ℝ)
    (θ₁ θ₂ : Fin m → ℝ) :
    jointStateMk P (x₁ - x₂) (θ₁ - θ₂) = jointStateMk P x₁ θ₁ - jointStateMk P x₂ θ₂ :=
  (jointStateSplit P).symm.map_sub (x₁, θ₁) (x₂, θ₂)
@[simp] theorem jointStateMk_smul {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (c : ℝ)
    (x : Fin n → ℝ) (θ : Fin m → ℝ) : jointStateMk P (c • x) (c • θ) = c • jointStateMk P x θ :=
  (jointStateSplit P).symm.map_smul c (x, θ)

private lemma ofWeightedEuclidean_jointStateMk {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (x : Fin n → ℝ) (θ : Fin m → ℝ) :
    Matrix.ofWeightedEuclidean (jointStateMk P x θ) = Sum.elim x θ := by
  ext (i | j)
  · exact congrFun (congrArg Prod.fst (jointStateSplit_jointStateMk P x θ)) i
  · exact congrFun (congrArg Prod.snd (jointStateSplit_jointStateMk P x θ)) j

/-- Weighted inner product `⟪[x, θ], [x', θ']⟫ = xᵀ P x' + θᵀ θ'`. -/
theorem inner_jointStateMk {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) [Fact P.PosDef]
    (x x' : Fin n → ℝ) (θ θ' : Fin m → ℝ) :
    ⟪jointStateMk P x θ, jointStateMk P x' θ'⟫_ℝ = x ⬝ᵥ (P *ᵥ x') + θ ⬝ᵥ θ' := by
  rw [Matrix.inner_weightedEuclidean_apply, ofWeightedEuclidean_jointStateMk,
    ofWeightedEuclidean_jointStateMk, blockWeightMatrix_def, Matrix.fromBlocks_mulVec,
    Matrix.dotProduct_block]
  simp [Matrix.zero_mulVec]

/-- Squared weighted norm `‖[x, θ]‖² = xᵀ P x + θᵀ θ`. -/
theorem norm_sq_jointStateMk {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) [Fact P.PosDef]
    (x : Fin n → ℝ) (θ : Fin m → ℝ) : ‖jointStateMk P x θ‖ ^ 2 = x ⬝ᵥ (P *ᵥ x) + θ ⬝ᵥ θ := by
  rw [← real_inner_self_eq_norm_sq, inner_jointStateMk]

theorem norm_sq_weightedEuclidean_blockWeightMatrix {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    [Fact P.PosDef] (z : Matrix.WeightedEuclidean (blockWeightMatrix P m)) :
    ‖z‖ ^ 2 = (jointStateSplit P z).1 ⬝ᵥ (P *ᵥ (jointStateSplit P z).1) +
        (jointStateSplit P z).2 ⬝ᵥ (jointStateSplit P z).2 := by
  conv_lhs => rw [← jointStateMk_jointStateSplit P z]
  exact norm_sq_jointStateMk P (jointStateSplit P z).1 (jointStateSplit P z).2

/-- Joint constraint set `𝒳 = ℝⁿ × 𝒦` inside `Matrix.WeightedEuclidean (blockWeightMatrix P m)`. -/
def jointConstraintSet {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (𝒦 : Set (Fin m → ℝ)) :
    Set (Matrix.WeightedEuclidean (blockWeightMatrix P m)) := {z | (jointStateSplit P z).2 ∈ 𝒦}
theorem jointConstraintSet_def {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (𝒦 : Set (Fin m → ℝ)) :
    jointConstraintSet P 𝒦 = {z | (jointStateSplit P z).2 ∈ 𝒦} := by rfl
@[simp, grind =] theorem mem_jointConstraintSet_iff {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (𝒦 : Set (Fin m → ℝ)) (z : Matrix.WeightedEuclidean (blockWeightMatrix P m)) :
    z ∈ jointConstraintSet P 𝒦 ↔ (jointStateSplit P z).2 ∈ 𝒦 := Iff.rfl

theorem nonempty_jointConstraintSet {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    {𝒦 : Set (Fin m → ℝ)} (h𝒦 : 𝒦.Nonempty) : (jointConstraintSet P 𝒦).Nonempty :=
  let ⟨θ, hθ⟩ := h𝒦; ⟨jointStateMk P 0 θ, by simpa using hθ⟩

theorem convex_jointConstraintSet {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    {𝒦 : Set (Fin m → ℝ)} (h𝒦 : Convex ℝ 𝒦) : Convex ℝ (jointConstraintSet P 𝒦) :=
  h𝒦.linear_preimage
    ((LinearMap.snd ℝ (Fin n → ℝ) (Fin m → ℝ)).comp (jointStateSplit P).toLinearMap)

theorem isClosed_jointConstraintSet {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) [Fact P.PosDef]
    {𝒦 : Set (Fin m → ℝ)} (h𝒦 : IsClosed 𝒦) : IsClosed (jointConstraintSet P 𝒦) := by
  have heq : (fun z : Matrix.WeightedEuclidean (blockWeightMatrix P m) ↦ (jointStateSplit P z).2) =
      fun z j ↦ ((Matrix.weightedEuclideanEquivLp (blockWeightMatrix P m)).symm z).ofLp
        (Sum.inr j) := by
    ext z j; simp [jointStateSplit_def, Matrix.weightedEuclideanEquivLp_symm_apply]
  refine h𝒦.preimage ?_; rw [heq]
  exact continuous_pi fun j ↦ (PiLp.continuous_apply 2 (fun _ : Fin n ⊕ Fin m ↦ ℝ) (Sum.inr j)).comp
    (Matrix.weightedEuclideanEquivLp (blockWeightMatrix P m)).symm.continuous

private lemma inner_toLp_eq_dotProduct {m : ℕ} (u v : Fin m → ℝ) :
    ⟪WithLp.toLp 2 u, WithLp.toLp 2 v⟫_ℝ = u ⬝ᵥ v := by
  rw [PiLp.inner_apply, dotProduct]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [RCLike.inner_apply, mul_comm]

/-- **Normal-cone product split**: `v ∈ N_{ℝⁿ × 𝒦}(z)` iff `vₓ = 0` and `v_θ ∈ N_𝒦(θ)`. -/
theorem mem_normalCone_jointConstraintSet_iff {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    [Fact P.PosDef] (𝒦 : Set (Fin m → ℝ))
    (z v : Matrix.WeightedEuclidean (blockWeightMatrix P m)) :
    v ∈ Optimization.normalCone (jointConstraintSet P 𝒦) z ↔
      (jointStateSplit P v).1 = 0 ∧
        WithLp.toLp 2 (jointStateSplit P v).2 ∈
          Optimization.normalCone (WithLp.toLp 2 '' 𝒦) (WithLp.toLp 2 (jointStateSplit P z).2) := by
  set x := (jointStateSplit P z).1; set θ := (jointStateSplit P z).2
  set vx := (jointStateSplit P v).1; set vθ := (jointStateSplit P v).2
  have hz : z = jointStateMk P x θ := (jointStateMk_jointStateSplit P z).symm
  have hv : v = jointStateMk P vx vθ := (jointStateMk_jointStateSplit P v).symm
  rw [Optimization.mem_normalCone_iff, Optimization.mem_normalCone_iff,
    mem_jointConstraintSet_iff, (WithLp.toLp_injective 2).mem_set_image]
  constructor
  · rintro ⟨hθ, hle⟩
    have hvx : vx = 0 := by
      have htest := hle (jointStateMk P (x + vx) θ) (by simpa [x, θ] using hθ)
      rw [hz, hv, ← jointStateMk_sub, inner_jointStateMk] at htest
      have hquad : vx ⬝ᵥ (P *ᵥ vx) ≤ 0 := by
        simpa [add_sub_cancel_left, sub_self, dotProduct_zero, add_zero] using htest
      by_contra hne
      linarith [show 0 < vx ⬝ᵥ (P *ᵥ vx) by
        simpa [star_trivial] using (Fact.out : P.PosDef).dotProduct_mulVec_pos hne]
    refine ⟨hvx, hθ, fun y ⟨θ', hθ', hy⟩ ↦ ?_⟩; subst hy
    have htest := hle (jointStateMk P x θ') (by simpa using hθ')
    rw [hz, hv, hvx, ← jointStateMk_sub, inner_jointStateMk, sub_self, Matrix.mulVec_zero,
      dotProduct_zero, zero_add] at htest
    rwa [← WithLp.toLp_sub, inner_toLp_eq_dotProduct]
  · rintro ⟨hvx, hθ, hle⟩
    refine ⟨hθ, fun z' hz' ↦ ?_⟩
    have hz'eq : z' = jointStateMk P (jointStateSplit P z').1 (jointStateSplit P z').2 :=
      (jointStateMk_jointStateSplit P z').symm
    rw [hz, hv, hz'eq, hvx, ← jointStateMk_sub, inner_jointStateMk, zero_dotProduct, zero_add]
    have htest := hle (WithLp.toLp 2 (jointStateSplit P z').2) ⟨_, hz', rfl⟩
    rwa [← WithLp.toLp_sub, inner_toLp_eq_dotProduct] at htest

/-- Direct `dotProduct` normal-cone split: `v ∈ N_{ℝⁿ × 𝒦}(z)` iff `θ ∈ 𝒦`, `vₓ = 0`, and
`(θ' - θ) ⬝ᵥ v_θ ≤ 0` for all `θ' ∈ 𝒦`. -/
theorem mem_normalCone_jointConstraintSet_dotProduct_iff {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    [Fact P.PosDef] (𝒦 : Set (Fin m → ℝ))
    (z v : Matrix.WeightedEuclidean (blockWeightMatrix P m)) :
    v ∈ Optimization.normalCone (jointConstraintSet P 𝒦) z ↔
      (jointStateSplit P z).2 ∈ 𝒦 ∧ (jointStateSplit P v).1 = 0 ∧
        ∀ θ' ∈ 𝒦, (θ' - (jointStateSplit P z).2) ⬝ᵥ (jointStateSplit P v).2 ≤ 0 := by
  rw [mem_normalCone_jointConstraintSet_iff, Optimization.mem_normalCone_iff,
    (WithLp.toLp_injective 2).mem_set_image]
  constructor
  · rintro ⟨hvx, hθ, hle⟩
    refine ⟨hθ, hvx, fun θ' hθ' ↦ ?_⟩
    have htest := hle (WithLp.toLp 2 θ') ⟨θ', hθ', rfl⟩
    rwa [← WithLp.toLp_sub, inner_toLp_eq_dotProduct, dotProduct_comm] at htest
  · rintro ⟨hθ, hvx, hle⟩
    refine ⟨hvx, hθ, fun _ ⟨θ', hθ', h⟩ ↦ ?_⟩
    rw [← h, ← WithLp.toLp_sub, inner_toLp_eq_dotProduct, dotProduct_comm]; exact hle θ' hθ'

end WeightedJointState

/-! ### 4. Hurwitz Lyapunov Equation `Aᵀ P + P A = -Q` -/

section HurwitzLyapunov

open scoped Matrix.Norms.L2Operator in
/-- **Existence and uniqueness of the positive-definite Lyapunov matrix**: if `A` is Hurwitz
stable and `Q` is positive definite, there exists a unique positive-definite `P` solving
`Aᵀ * P + P * A = -Q`. -/
theorem existsUnique_posDef_lyapunov {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A Q : Matrix ι ι ℝ} (hA : A.IsHurwitzStable) (hQ : Q.PosDef) :
    ∃! P : Matrix ι ι ℝ, P.PosDef ∧ Aᵀ * P + P * A = -Q := by
  let Φ : Matrix.symMatrixSubmodule ι ℝ →ₗ[ℝ] Matrix.symMatrixSubmodule ι ℝ := 0
  have hΦ : Matrix.IsPositiveSymOp Φ := fun _ _ ↦ Matrix.PosSemidef.zero
  have hAT : Aᵀ.IsHurwitzStable := (Matrix.isHurwitzStable_transpose_iff A).mpr hA
  have hL : Matrix.IsHurwitzOp (Matrix.lyapunovSymCLM Aᵀ) :=
    (Matrix.isHurwitzOp_lyapunovSymCLM_iff_isHurwitzStable Aᵀ).mpr hAT
  have hsr : spectralRadius ℂ ((Ring.inverse (Matrix.lyapunovSymCLM Aᵀ)).comp
      Φ.toContinuousLinearMap).complexify < 1 := by
    rw [show ((Ring.inverse (Matrix.lyapunovSymCLM Aᵀ)).comp
        Φ.toContinuousLinearMap).complexify = 0 by ext z <;> simp [Φ],
      spectrum.spectralRadius_zero]; exact zero_lt_one
  have h51 : (Matrix.IsHurwitzOp (Matrix.lyapunovSymCLM Aᵀ) ∧
      spectralRadius ℂ ((Ring.inverse (Matrix.lyapunovSymCLM Aᵀ)).comp
        Φ.toContinuousLinearMap).complexify < 1) ↔
      ∀ Y : Matrix.symMatrixSubmodule ι ℝ, Y.1.PosDef → ∃ X : Matrix.symMatrixSubmodule ι ℝ,
        X.1.PosDef ∧ Matrix.lyapunovSymMap Aᵀ X + Φ X = -Y :=
    (Matrix.tfae_positiveLyapunov_sym Aᵀ Φ hΦ).out 5 1
  obtain ⟨P, hP_pos, hP_eq⟩ := h51.mp ⟨hL, hsr⟩ ⟨Q, hQ.isHermitian.isSymm⟩ hQ
  have hP_lyap : Aᵀ * P.1 + P.1 * A = -Q := by simpa [Φ] using congrArg Subtype.val hP_eq
  refine ⟨P.1, ⟨hP_pos, hP_lyap⟩, fun P' ⟨hP'_pos, hP'_lyap⟩ ↦ ?_⟩
  let L := Matrix.lyapunovSymCLM Aᵀ
  let P'sym : Matrix.symMatrixSubmodule ι ℝ := ⟨P', hP'_pos.isHermitian.isSymm⟩
  have hsame : L P'sym = L P := Subtype.ext <| by simp [L, P'sym, hP'_lyap, hP_lyap]
  have hinv := congrArg (fun M ↦ Ring.inverse L M) hsame
  have hcancel (Z : Matrix.symMatrixSubmodule ι ℝ) : Ring.inverse L (L Z) = Z := by
    simpa [ContinuousLinearMap.mul_def] using congrArg (fun g : Matrix.symMatrixSubmodule ι ℝ →L[ℝ]
        Matrix.symMatrixSubmodule ι ℝ ↦ g Z)
      (Ring.inverse_mul_cancel L (Matrix.isUnit_lyapunovSymCLM_of_isHurwitzStable hAT))
  rw [hcancel P'sym, hcancel P] at hinv; exact congrArg Subtype.val hinv

end HurwitzLyapunov

/-! ### 5. Adaptive Lyapunov Function, Update Law, Itô Drift, and Foster–Lyapunov Bounds -/

section AdaptiveLyapunov

/-- Adaptive Lyapunov function `V(z) = xᵀ P x + ‖θ - θ̄‖² + 1`. -/
def adaptiveLyapunov {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (θBar : Fin m → ℝ)
    (z : Matrix.WeightedEuclidean (blockWeightMatrix P m)) : ℝ :=
  let p := jointStateSplit P z
  p.1 ⬝ᵥ (P *ᵥ p.1) + (p.2 - θBar) ⬝ᵥ (p.2 - θBar) + 1
theorem adaptiveLyapunov_def {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (θBar : Fin m → ℝ)
    (z : Matrix.WeightedEuclidean (blockWeightMatrix P m)) :
    adaptiveLyapunov P θBar z = (jointStateSplit P z).1 ⬝ᵥ (P *ᵥ (jointStateSplit P z).1) +
      ((jointStateSplit P z).2 - θBar) ⬝ᵥ ((jointStateSplit P z).2 - θBar) + 1 := by rfl
@[simp, grind =] theorem adaptiveLyapunov_jointStateMk {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (θBar : Fin m → ℝ) (x : Fin n → ℝ) (θ : Fin m → ℝ) :
    adaptiveLyapunov P θBar (jointStateMk P x θ) =
      x ⬝ᵥ (P *ᵥ x) + (θ - θBar) ⬝ᵥ (θ - θBar) + 1 := by simp [adaptiveLyapunov_def]

/-- Shifted-norm representation `V(z) = ‖z - [0, θ̄]‖² + 1`. -/
theorem adaptiveLyapunov_eq_norm_sq_sub {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) [Fact P.PosDef]
    (θBar : Fin m → ℝ) (z : Matrix.WeightedEuclidean (blockWeightMatrix P m)) :
    adaptiveLyapunov P θBar z = ‖z - jointStateMk P 0 θBar‖ ^ 2 + 1 := by
  conv_lhs => rw [← jointStateMk_jointStateSplit P z]
  conv_rhs => rw [← jointStateMk_jointStateSplit P z, ← jointStateMk_sub, sub_zero]
  rw [adaptiveLyapunov_jointStateMk, norm_sq_jointStateMk]

theorem adaptiveLyapunov_eq_shifted_norm_sq {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) [Fact P.PosDef]
    (θBar : Fin m → ℝ) (x : Fin n → ℝ) (θ : Fin m → ℝ) :
    adaptiveLyapunov P θBar (jointStateMk P x θ) = ‖jointStateMk P x (θ - θBar)‖ ^ 2 + 1 := by
  rw [adaptiveLyapunov_jointStateMk, norm_sq_jointStateMk]

theorem one_le_adaptiveLyapunov {n m : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosSemidef)
    (θBar : Fin m → ℝ) (z : Matrix.WeightedEuclidean (blockWeightMatrix P m)) :
    1 ≤ adaptiveLyapunov P θBar z := by
  have hx : 0 ≤ (jointStateSplit P z).1 ⬝ᵥ (P *ᵥ (jointStateSplit P z).1) := by
    simpa [star_trivial] using hP.dotProduct_mulVec_nonneg (jointStateSplit P z).1
  rw [adaptiveLyapunov_def]; linarith [dotProduct_self_nn ((jointStateSplit P z).2 - θBar)]

theorem continuous_adaptiveLyapunov {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) [Fact P.PosDef]
    (θBar : Fin m → ℝ) : Continuous (adaptiveLyapunov P θBar) := by
  rw [show adaptiveLyapunov P θBar = fun z ↦ ‖z - jointStateMk P 0 θBar‖ ^ 2 + 1 from
    funext (adaptiveLyapunov_eq_norm_sq_sub P θBar)]
  exact ((continuous_id.sub continuous_const).norm.pow 2).add continuous_const

/-- Adaptive parameter update law `R(z) = S⁻¹(Λ(x) xᵀ P B)`. -/
def adaptiveUpdate {n L ell : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin ell) ℝ)
    (Λ : (Fin n → ℝ) → Fin L → ℝ) (x : Fin n → ℝ) : Fin (L * ell) → ℝ :=
  (reshapeEquiv L ell).symm (Matrix.vecMulVec (Λ x) x * P * B)
theorem adaptiveUpdate_def {n L ell : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin ell) ℝ) (Λ : (Fin n → ℝ) → Fin L → ℝ) (x : Fin n → ℝ) :
    adaptiveUpdate P B Λ x = (reshapeEquiv L ell).symm (Matrix.vecMulVec (Λ x) x * P * B) := by rfl
@[simp, grind =] theorem reshapeEquiv_adaptiveUpdate_eq_vecMulVec {n L ell : ℕ}
    (P : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin ell) ℝ)
    (Λ : (Fin n → ℝ) → Fin L → ℝ) (x : Fin n → ℝ) :
    reshapeEquiv L ell (adaptiveUpdate P B Λ x) = Matrix.vecMulVec (Λ x) x * P * B :=
  (reshapeEquiv L ell).apply_symm_apply _
theorem reshapeEquiv_adaptiveUpdate_apply {n L ell : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin ell) ℝ) (Λ : (Fin n → ℝ) → Fin L → ℝ) (x : Fin n → ℝ)
    (i : Fin L) (j : Fin ell) :
    reshapeEquiv L ell (adaptiveUpdate P B Λ x) i j = Λ x i * (x ⬝ᵥ (P *ᵥ (fun k ↦ B k j))) := by
  rw [reshapeEquiv_adaptiveUpdate_eq_vecMulVec]
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Joint closed-loop adaptive RSDE drift `H(z) = [A x + B (Θ̄ - Θ)ᵀ Λ(x), R(z)]`. -/
def adaptiveDrift {n L ell : ℕ} (A P : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin ell) ℝ)
    (Λ : (Fin n → ℝ) → Fin L → ℝ) (θBar : Fin (L * ell) → ℝ)
    (z : Matrix.WeightedEuclidean (blockWeightMatrix P (L * ell))) :
    Matrix.WeightedEuclidean (blockWeightMatrix P (L * ell)) :=
  let p := jointStateSplit P z
  jointStateMk P (closedLoopDriftX A B Λ (reshapeEquiv L ell θBar) (reshapeEquiv L ell p.2) p.1)
    (adaptiveUpdate P B Λ p.1)
theorem adaptiveDrift_def {n L ell : ℕ} (A P : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin ell) ℝ) (Λ : (Fin n → ℝ) → Fin L → ℝ) (θBar : Fin (L * ell) → ℝ)
    (z : Matrix.WeightedEuclidean (blockWeightMatrix P (L * ell))) :
    adaptiveDrift A P B Λ θBar z = jointStateMk P
      (closedLoopDriftX A B Λ (reshapeEquiv L ell θBar)
        (reshapeEquiv L ell (jointStateSplit P z).2) (jointStateSplit P z).1)
      (adaptiveUpdate P B Λ (jointStateSplit P z).1) := by rfl
@[simp, grind =] theorem jointStateSplit_adaptiveDrift {n L ell : ℕ}
    (A P : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin ell) ℝ)
    (Λ : (Fin n → ℝ) → Fin L → ℝ) (θBar : Fin (L * ell) → ℝ)
    (z : Matrix.WeightedEuclidean (blockWeightMatrix P (L * ell))) :
    jointStateSplit P (adaptiveDrift A P B Λ θBar z) =
      (closedLoopDriftX A B Λ (reshapeEquiv L ell θBar)
          (reshapeEquiv L ell (jointStateSplit P z).2) (jointStateSplit P z).1,
        adaptiveUpdate P B Λ (jointStateSplit P z).1) := by simp [adaptiveDrift_def]

/-- **Exact Itô drift cancellation**: with `P` symmetric solving `Aᵀ P + P A = -Q`,
the parameter-error cross terms cancel identically, leaving `-xᵀ Q x`. -/
theorem adaptiveLyapunov_ito_drift {n L ell : ℕ} {A P Q : Matrix (Fin n) (Fin n) ℝ}
    (B : Matrix (Fin n) (Fin ell) ℝ) (Λ : (Fin n → ℝ) → Fin L → ℝ) (hPsym : P.IsSymm)
    (hLyap : Aᵀ * P + P * A = -Q) (x : Fin n → ℝ) (θ θBar : Fin (L * ell) → ℝ) :
    2 * (x ⬝ᵥ (P *ᵥ closedLoopDriftX A B Λ
        (reshapeEquiv L ell θBar) (reshapeEquiv L ell θ) x)) +
      2 * ((θ - θBar) ⬝ᵥ adaptiveUpdate P B Λ x) = -(x ⬝ᵥ (Q *ᵥ x)) := by
  set Theta := reshapeEquiv L ell θ; set ThetaBar := reshapeEquiv L ell θBar
  have hQ_quad : 2 * (x ⬝ᵥ (P *ᵥ (A *ᵥ x))) = -(x ⬝ᵥ (Q *ᵥ x)) := by
    have hPA : x ⬝ᵥ (P *ᵥ (A *ᵥ x)) = x ⬝ᵥ ((P * A) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
    have hAP : x ⬝ᵥ (P *ᵥ (A *ᵥ x)) = x ⬝ᵥ ((Aᵀ * P) *ᵥ x) := by
      calc x ⬝ᵥ (P *ᵥ (A *ᵥ x)) = (Pᵀ *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
              rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
        _ = (Aᵀ *ᵥ (P *ᵥ x)) ⬝ᵥ x := by
              rw [hPsym.eq, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]
        _ = x ⬝ᵥ ((Aᵀ * P) *ᵥ x) := by rw [dotProduct_comm, Matrix.mulVec_mulVec]
    calc 2 * (x ⬝ᵥ (P *ᵥ (A *ᵥ x))) = x ⬝ᵥ ((Aᵀ * P + P * A) *ᵥ x) := by
            rw [Matrix.add_mulVec, dotProduct_add, ← hPA, ← hAP]; ring
      _ = -(x ⬝ᵥ (Q *ᵥ x)) := by rw [hLyap, Matrix.neg_mulVec, dotProduct_neg]
  have hcross : x ⬝ᵥ (P *ᵥ (B *ᵥ ((ThetaBar - Theta)ᵀ *ᵥ Λ x))) =
      -((θ - θBar) ⬝ᵥ adaptiveUpdate P B Λ x) := by
    rw [Matrix.mulVec_mulVec, show ThetaBar - Theta = -(Theta - ThetaBar) by abel,
      Matrix.transpose_neg, Matrix.neg_mulVec, Matrix.mulVec_neg, dotProduct_neg,
      dotProduct_mul_mulVec_transpose_eq_trace, dotProduct_eq_trace_mul_reshape L ell, map_sub,
      reshapeEquiv_adaptiveUpdate_eq_vecMulVec]
  rw [closedLoopDriftX_def, Matrix.mulVec_add, dotProduct_add, mul_add, hQ_quad, hcross]; ring

/-- **Normal-cone reflection dissipation**: if `v ∈ N_{ℝⁿ × 𝒦}([x, θ])` and `θ̄ ∈ 𝒦`, then
`-(θ - θ̄) ⬝ᵥ v_θ ≤ 0`. -/
theorem adaptiveLyapunov_normalCone_nonpos {n m : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    [Fact P.PosDef] {𝒦 : Set (Fin m → ℝ)} {x : Fin n → ℝ} {θ θBar : Fin m → ℝ}
    {v : Matrix.WeightedEuclidean (blockWeightMatrix P m)} (hθBar : θBar ∈ 𝒦)
    (hv : v ∈ Optimization.normalCone (jointConstraintSet P 𝒦) (jointStateMk P x θ)) :
    -((θ - θBar) ⬝ᵥ (jointStateSplit P v).2) ≤ 0 := by
  have hle := ((mem_normalCone_jointConstraintSet_dotProduct_iff P 𝒦 _ _).mp hv).2.2 θBar hθBar
  simp only [jointStateSplit_jointStateMk] at hle
  rwa [← neg_dotProduct, show -(θ - θBar) = θBar - θ by abel]

/-- **Generator upper bound**: combining drift cancellation, normal-cone dissipation, and
quadratic-variation traces yields `-xᵀ Q x + tr(G_xᵀ P G_x) + tr(G_θᵀ G_θ)`. -/
theorem adaptiveLyapunov_ito_generator_le {n L ell : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (P : Matrix (Fin n) (Fin n) ℝ) {Q : Matrix (Fin n) (Fin n) ℝ} [Fact P.PosDef]
    (B : Matrix (Fin n) (Fin ell) ℝ) (Λ : (Fin n → ℝ) → Fin L → ℝ)
    (Gx : Matrix (Fin n) (Fin n) ℝ) (Gθ : Matrix (Fin (L * ell)) (Fin (L * ell)) ℝ)
    {𝒦 : Set (Fin (L * ell) → ℝ)} (hLyap : Aᵀ * P + P * A = -Q) (x : Fin n → ℝ)
    {θ θBar : Fin (L * ell) → ℝ} {v : Matrix.WeightedEuclidean (blockWeightMatrix P (L * ell))}
    (hθBar : θBar ∈ 𝒦)
    (hv : v ∈ Optimization.normalCone (jointConstraintSet P 𝒦) (jointStateMk P x θ)) :
    2 * (x ⬝ᵥ (P *ᵥ closedLoopDriftX A B Λ
        (reshapeEquiv L ell θBar) (reshapeEquiv L ell θ) x)) +
      2 * ((θ - θBar) ⬝ᵥ adaptiveUpdate P B Λ x) +
      (Gxᵀ * P * Gx).trace + (Gθᵀ * Gθ).trace -
      2 * ((θ - θBar) ⬝ᵥ (jointStateSplit P v).2) ≤
      -(x ⬝ᵥ (Q *ᵥ x)) + (Gxᵀ * P * Gx).trace + (Gθᵀ * Gθ).trace := by
  linarith [adaptiveLyapunov_ito_drift B Λ (Fact.out : P.PosDef).isHermitian.isSymm
    hLyap x θ θBar, adaptiveLyapunov_normalCone_nonpos P hθBar hv]

private lemma trace_transpose_mul_posSemidef_nonneg {n : Type*} [Fintype n]
    {P : Matrix n n ℝ} (hP : P.PosSemidef) (G : Matrix n n ℝ) : 0 ≤ (Gᵀ * P * G).trace := by
  simp only [Matrix.trace, Matrix.diag_apply]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  have hquad : (Gᵀ * P * G) j j = (fun r ↦ G r j) ⬝ᵥ (P *ᵥ fun k ↦ G k j) := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec, dotProduct,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hquad]; simpa [star_trivial] using hP.dotProduct_mulVec_nonneg (fun k ↦ G k j)

/-- Foster–Lyapunov contraction rate `λ = λ_min(Q) / λ_max(P)`. -/
def adaptiveLyapunovLam {n : ℕ} [NeZero n] {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) : ℝ :=
  hQ.isHermitian.minEigenvalue / hP.isHermitian.maxEigenvalue
theorem adaptiveLyapunovLam_def {n : ℕ} [NeZero n] {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) :
    adaptiveLyapunovLam hP hQ =
      hQ.isHermitian.minEigenvalue / hP.isHermitian.maxEigenvalue := by rfl
theorem adaptiveLyapunovLam_pos {n : ℕ} [NeZero n] {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) : 0 < adaptiveLyapunovLam hP hQ :=
  div_pos hQ.minEigenvalue_pos
    (lt_of_lt_of_le hP.minEigenvalue_pos hP.isHermitian.minEigenvalue_le_maxEigenvalue)

/-- Foster–Lyapunov constant `C = tr(G_xᵀ P G_x) + tr(G_θᵀ G_θ) + λ (D² + 1)`. -/
def adaptiveLyapunovConst {n m : ℕ} [NeZero n] {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) (Gx : Matrix (Fin n) (Fin n) ℝ)
    (Gθ : Matrix (Fin m) (Fin m) ℝ) (D : ℝ) : ℝ :=
  (Gxᵀ * P * Gx).trace + (Gθᵀ * Gθ).trace + adaptiveLyapunovLam hP hQ * (D ^ 2 + 1)
theorem adaptiveLyapunovConst_def {n m : ℕ} [NeZero n] {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) (Gx : Matrix (Fin n) (Fin n) ℝ)
    (Gθ : Matrix (Fin m) (Fin m) ℝ) (D : ℝ) :
    adaptiveLyapunovConst hP hQ Gx Gθ D =
      (Gxᵀ * P * Gx).trace + (Gθᵀ * Gθ).trace + adaptiveLyapunovLam hP hQ * (D ^ 2 + 1) := by rfl
theorem adaptiveLyapunovConst_pos {n m : ℕ} [NeZero n] {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) (Gx : Matrix (Fin n) (Fin n) ℝ)
    (Gθ : Matrix (Fin m) (Fin m) ℝ) (D : ℝ) : 0 < adaptiveLyapunovConst hP hQ Gx Gθ D := by
  have htr1 := trace_transpose_mul_posSemidef_nonneg hP.posSemidef Gx
  have htr2 : 0 ≤ (Gθᵀ * (1 : Matrix (Fin m) (Fin m) ℝ) * Gθ).trace :=
    trace_transpose_mul_posSemidef_nonneg Matrix.PosSemidef.one Gθ
  simp only [Matrix.mul_one] at htr2
  rw [adaptiveLyapunovConst_def]
  linarith [mul_pos (adaptiveLyapunovLam_pos hP hQ) (by positivity : 0 < D ^ 2 + 1)]

/-- **Foster–Lyapunov eigenvalue-diameter inequality**: for `[NeZero n]`, positive-definite `P, Q`,
and `θ, θ̄ ∈ 𝒦` with diameter bound `D`, `-xᵀ Q x + tr(G_xᵀ P G_x) + tr(G_θᵀ G_θ) ≤ C - λ V(z)`. -/
theorem adaptiveLyapunov_foster_bound {n m : ℕ} [NeZero n] {P Q : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) (hQ : Q.PosDef) (Gx : Matrix (Fin n) (Fin n) ℝ)
    (Gθ : Matrix (Fin m) (Fin m) ℝ) {𝒦 : Set (Fin m → ℝ)} {D : ℝ}
    (hD : ∀ θ₁ ∈ 𝒦, ∀ θ₂ ∈ 𝒦, ‖WithLp.toLp 2 (θ₁ - θ₂)‖ ≤ D)
    {θ θBar : Fin m → ℝ} (hθ : θ ∈ 𝒦) (hθBar : θBar ∈ 𝒦) (x : Fin n → ℝ) :
    -(x ⬝ᵥ (Q *ᵥ x)) + (Gxᵀ * P * Gx).trace + (Gθᵀ * Gθ).trace ≤
      adaptiveLyapunovConst hP hQ Gx Gθ D -
        adaptiveLyapunovLam hP hQ * adaptiveLyapunov P θBar (jointStateMk P x θ) := by
  have hPmax : 0 < hP.isHermitian.maxEigenvalue :=
    lt_of_lt_of_le hP.minEigenvalue_pos hP.isHermitian.minEigenvalue_le_maxEigenvalue
  have hlam := adaptiveLyapunovLam_pos hP hQ
  have hlam_quad : adaptiveLyapunovLam hP hQ * (x ⬝ᵥ (P *ᵥ x)) ≤ x ⬝ᵥ (Q *ᵥ x) := by
    have h1 := mul_le_mul_of_nonneg_left (hP.isHermitian.dotProduct_le_maxEigenvalue_mul x) hlam.le
    have h2 : adaptiveLyapunovLam hP hQ * (hP.isHermitian.maxEigenvalue * (x ⬝ᵥ x)) =
        hQ.isHermitian.minEigenvalue * (x ⬝ᵥ x) := by
      rw [adaptiveLyapunovLam_def]; field_simp [hPmax.ne']
    exact (h1.trans_eq h2).trans (hQ.isHermitian.minEigenvalue_mul_dotProduct_le x)
  have hθ_norm_sq : (θ - θBar) ⬝ᵥ (θ - θBar) ≤ D ^ 2 := by
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hD θ hθ θBar hθBar) 2
    rwa [EuclideanSpace.norm_sq_eq, show ∑ i, ‖(WithLp.toLp 2 (θ - θBar)) i‖ ^ 2 =
      (θ - θBar) ⬝ᵥ (θ - θBar) by simp [dotProduct, Real.norm_eq_abs, sq]] at hsq
  have hV_le : adaptiveLyapunov P θBar (jointStateMk P x θ) ≤ x ⬝ᵥ (P *ᵥ x) + (D ^ 2 + 1) := by
    rw [adaptiveLyapunov_jointStateMk]; linarith
  have hlamV : adaptiveLyapunovLam hP hQ * adaptiveLyapunov P θBar (jointStateMk P x θ) ≤
      x ⬝ᵥ (Q *ᵥ x) + adaptiveLyapunovLam hP hQ * (D ^ 2 + 1) := by
    have hmul := mul_le_mul_of_nonneg_left hV_le hlam.le
    rw [mul_add] at hmul; linarith
  rw [adaptiveLyapunovConst_def]; linarith

end AdaptiveLyapunov

end Papers.arxiv_2109_12198
