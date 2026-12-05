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

public import Papers.arxiv_2102_02403.BandwidthConstraints
public import Papers.arxiv_2102_02403.GradientH2
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Tactic

/-!
# Inner Reweighted `\ell_1` ADMM Formulation and Augmented Lagrangian (`O2.0`)

This module formalizes the inner-loop reweighted `\ell_1` ADMM formulation **O2.0** from Section
IV-A (``, ``, eqs. `(35a)`–`(38c)`) of
Nandini Negi and Aranya Chakrabortty, *Optimal Co-Designs of Communication and Control in
Bandwidth-Constrained Cyber-Physical Systems* (`arXiv:2102.02403v1`).

## Main declarations

- `Papers.arxiv_2102_02403.frobeniusNormSq`: squared Frobenius norm `\|A\|_F^2`.
- `Papers.arxiv_2102_02403.weightedL1`, `Papers.arxiv_2102_02403.reweightedMatrix`: weighted
  `\ell_1` regularizer and iterative reweighting update `(36)`.
- `Papers.arxiv_2102_02403.o20Obj`, `Papers.arxiv_2102_02403.IsO20Feasible`,
  `Papers.arxiv_2102_02403.admmAugLagrangian`, `Papers.arxiv_2102_02403.admmU`,
  `Papers.arxiv_2102_02403.admmV`, `Papers.arxiv_2102_02403.admmDualUpdate`,
  `Papers.arxiv_2102_02403.kMinObj`, `Papers.arxiv_2102_02403.fMinObj`: program **O2.0**,
  augmented Lagrangian `(37)`, and exact square-completion identities `(38a)`–`(38c)`.
- `Papers.arxiv_2102_02403.admmGradPhi1`, `Papers.arxiv_2102_02403.admmHalfGradPhi1`,
  `Papers.arxiv_2102_02403.hasDerivAt_kMinObj_dir`: gradient and directional derivative of
  the `K`-min objective `\Phi_1` unified with `GradientH2.h2Cost_hasDerivAt_K`.

## Source correspondence

- ``–`` (eqs. `(35a)`–`(38c)`), `` (eq. `(36)`).
-/

@[expose] public section

namespace Papers.arxiv_2102_02403

open scoped Matrix MatrixOrder

/-! ### 1. Frobenius Norm Squared and Reweighted `\ell_1` Regularizer -/

section WeightedL1

/-- Squared Frobenius norm `\|A\|_F^2 = \sum_{i,j} A_{ij}^2`. -/
def frobeniusNormSq {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℝ) : ℝ :=
  ∑ i : α, ∑ j : β, A i j ^ 2

theorem frobeniusNormSq_def {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℝ) :
    frobeniusNormSq A = ∑ i : α, ∑ j : β, A i j ^ 2 := rfl

theorem frobeniusNormSq_nonneg {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℝ) :
    0 ≤ frobeniusNormSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem frobeniusNormSq_eq_zero_iff {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℝ) :
    frobeniusNormSq A = 0 ↔ A = 0 := by
  rw [frobeniusNormSq]
  constructor
  · intro h
    ext i j
    have hi : ∑ j' : β, A i j' ^ 2 = 0 :=
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) |>.mp
        h i (Finset.mem_univ i)
    have hj : A i j ^ 2 = 0 :=
      Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _) |>.mp hi j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hj
  · rintro rfl
    simp

theorem frobeniusNormSq_eq_trace {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℝ) :
    frobeniusNormSq A = (Aᵀ * A).trace := by
  simp only [frobeniusNormSq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, sq]
  rw [Finset.sum_comm]

theorem frobeniusNormSq_add_smul {α β : Type*} [Fintype α] [Fintype β] (A B : Matrix α β ℝ)
    (t : ℝ) :
    frobeniusNormSq (A + t • B) =
      frobeniusNormSq A + 2 * t * (Bᵀ * A).trace + t ^ 2 * frobeniusNormSq B := by
  simp only [frobeniusNormSq, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace,
    Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  have h1 : (∑ i : α, ∑ j : β, (A i j + t * B i j) ^ 2) =
      (∑ i : α, ∑ j : β, A i j ^ 2) +
        2 * t * (∑ i : α, ∑ j : β, B i j * A i j) +
        t ^ 2 * (∑ i : α, ∑ j : β, B i j ^ 2) := by
    simp only [add_sq, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
  rw [h1, Finset.sum_comm (f := fun j i ↦ B i j * A i j)]

section FrobeniusNormBridge

open scoped Matrix.Norms.Frobenius

theorem frobeniusNormSq_eq_norm_sq {α β : Type*} [Fintype α] [Fintype β] (A : Matrix α β ℝ) :
    frobeniusNormSq A = ‖A‖ ^ 2 := by
  rw [frobeniusNormSq_eq_trace, ← Matrix.conjTranspose_eq_transpose_of_trivial A,
    ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, real_inner_self_eq_norm_sq]

end FrobeniusNormBridge

/-- Weighted `\ell_1` sparsity regularizer `\|W \circ F\|_1 = \sum_{i,j} W_{ij} |F_{ij}|`. -/
def weightedL1 {m n : ℕ} (W F : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, W i j * |F i j|

theorem weightedL1_def {m n : ℕ} (W F : Matrix (Fin m) (Fin n) ℝ) :
    weightedL1 W F = ∑ i : Fin m, ∑ j : Fin n, W i j * |F i j| := rfl

/-- Iteratively reweighted `\ell_1` weight matrix with `(i, j)` entry
`(|F_{ij}| + \varepsilon)^{-1}`. -/
noncomputable def reweightedMatrix {m n : ℕ} (eps : ℝ) (F : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (|F i j| + eps)⁻¹

theorem reweightedMatrix_def {m n : ℕ} (eps : ℝ) (F : Matrix (Fin m) (Fin n) ℝ) :
    reweightedMatrix eps F = Matrix.of fun i j ↦ (|F i j| + eps)⁻¹ := rfl

@[simp]
theorem reweightedMatrix_apply {m n : ℕ} (eps : ℝ) (F : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) :
    reweightedMatrix eps F i j = (|F i j| + eps)⁻¹ := rfl

theorem reweightedMatrix_pos {m n : ℕ} {eps : ℝ} (heps : 0 < eps)
    (F : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    0 < reweightedMatrix eps F i j := by
  simp only [reweightedMatrix_apply, inv_pos]
  linarith [abs_nonneg (F i j)]

end WeightedL1

/-! ### 2. Inner ADMM Problem, Augmented Lagrangian, and Square Completion -/

section AugmentedLagrangian

/-- Inner ADMM objective `J(K, \tau_o, c) + \gamma \|W \circ F\|_1`. -/
noncomputable def o20Obj {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn) (tauO c gamma : ℝ)
    (W K F : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  h2Cost (N := N) wts T K tauO c + gamma * weightedL1 W F

theorem o20Obj_def {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn) (tauO c gamma : ℝ)
    (W K F : Matrix (Fin m) (Fin n) ℝ) :
    o20Obj (N := N) wts T tauO c gamma W K F =
      h2Cost (N := N) wts T K tauO c + gamma * weightedL1 W F := rfl

/-- Feasibility predicate for the inner ADMM subproblem with fixed delays `(\tau_o, c)`,
requiring `(K, \tau_o, c) \in \mathbb{K}` and consensus `K = F`. -/
def IsO20Feasible {N n m r ncn : ℕ} [NeZero N] (plant : CpsPlant n m r)
    (T : CyberTopology n m ncn) (tauO c : ℝ) (K F : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  InStabilitySet (N := N) plant T (K, tauO, c) ∧ K = F

theorem isO20Feasible_iff {N n m r ncn : ℕ} [NeZero N] (plant : CpsPlant n m r)
    (T : CyberTopology n m ncn) (tauO c : ℝ) (K F : Matrix (Fin m) (Fin n) ℝ) :
    IsO20Feasible (N := N) plant T tauO c K F ↔
      InStabilitySet (N := N) plant T (K, tauO, c) ∧ K = F :=
  Iff.rfl

/-- Agreement between the inner ADMM objective and the delay-gain co-design objective when
`\tau_o \ne 0` and consensus `K = F` holds. -/
theorem o20Obj_eq_o1Obj_of_eq {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn) {tauO : ℝ} (htau : tauO ≠ 0)
    (c gamma : ℝ) (W K F : Matrix (Fin m) (Fin n) ℝ) (hKF : K = F) :
    o20Obj (N := N) wts T tauO c gamma W K F =
      o1Obj (N := N) wts T (fun X ↦ gamma * weightedL1 W X) K (c * tauO) tauO := by
  subst hKF
  rw [o20Obj_def, o1Obj_def, mul_div_cancel_right₀ c htau]

/-- Augmented Lagrangian `\mathcal{L}_\rho` for the inner ADMM split `K = F`. -/
noncomputable def admmAugLagrangian {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn) (tauO c gamma rho : ℝ)
    (W K F Theta : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  h2Cost (N := N) wts T K tauO c + gamma * weightedL1 W F +
    (Thetaᵀ * (K - F)).trace + (rho / 2) * frobeniusNormSq (K - F)

theorem admmAugLagrangian_def {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn) (tauO c gamma rho : ℝ)
    (W K F Theta : Matrix (Fin m) (Fin n) ℝ) :
    admmAugLagrangian (N := N) wts T tauO c gamma rho W K F Theta =
      h2Cost (N := N) wts T K tauO c + gamma * weightedL1 W F +
        (Thetaᵀ * (K - F)).trace + (rho / 2) * frobeniusNormSq (K - F) := rfl

theorem admmAugLagrangian_eq_o20Obj_of_eq {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn) (tauO c gamma rho : ℝ)
    (W K F Theta : Matrix (Fin m) (Fin n) ℝ) (hKF : K = F) :
    admmAugLagrangian (N := N) wts T tauO c gamma rho W K F Theta =
      o20Obj (N := N) wts T tauO c gamma W K F := by
  subst hKF
  simp [admmAugLagrangian, o20Obj, frobeniusNormSq]

/-- Auxiliary primal target matrix `U = F - \rho^{-1} \Theta` for the `K`-min step. -/
noncomputable def admmU {m n : ℕ} (rho : ℝ) (F Theta : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  F - rho⁻¹ • Theta

theorem admmU_def {m n : ℕ} (rho : ℝ) (F Theta : Matrix (Fin m) (Fin n) ℝ) :
    admmU rho F Theta = F - rho⁻¹ • Theta := rfl

/-- Auxiliary primal target matrix `V = K + \rho^{-1} \Theta` for the `F`-min step. -/
noncomputable def admmV {m n : ℕ} (rho : ℝ) (K Theta : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  K + rho⁻¹ • Theta

theorem admmV_def {m n : ℕ} (rho : ℝ) (K Theta : Matrix (Fin m) (Fin n) ℝ) :
    admmV rho K Theta = K + rho⁻¹ • Theta := rfl

/-- ADMM dual Lagrange multiplier update `\Theta + \rho (K - F)`. -/
def admmDualUpdate {m n : ℕ} (rho : ℝ) (Theta K F : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  Theta + rho • (K - F)

theorem admmDualUpdate_def {m n : ℕ} (rho : ℝ) (Theta K F : Matrix (Fin m) (Fin n) ℝ) :
    admmDualUpdate rho Theta K F = Theta + rho • (K - F) := rfl

theorem admmDualUpdate_eq_self_iff {m n : ℕ} {rho : ℝ} (hrho : rho ≠ 0)
    (Theta K F : Matrix (Fin m) (Fin n) ℝ) :
    admmDualUpdate rho Theta K F = Theta ↔ K = F := by
  rw [admmDualUpdate_def, add_eq_left, smul_eq_zero]
  simp [hrho, sub_eq_zero]

/-- Smooth `K`-min objective `\Phi_1(K) = J(K) + (\rho / 2) \|K - U\|_F^2`. -/
noncomputable def kMinObj {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn) (tauO c rho : ℝ)
    (U K : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  h2Cost (N := N) wts T K tauO c + (rho / 2) * frobeniusNormSq (K - U)

theorem kMinObj_def {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn) (tauO c rho : ℝ)
    (U K : Matrix (Fin m) (Fin n) ℝ) :
    kMinObj (N := N) wts T tauO c rho U K =
      h2Cost (N := N) wts T K tauO c + (rho / 2) * frobeniusNormSq (K - U) := rfl

/-- Nonsmooth `F`-min objective `\Phi_2(F) = \gamma \|W \circ F\|_1 + (\rho / 2) \|F - V\|_F^2`.
-/
noncomputable def fMinObj {m n : ℕ} (gamma rho : ℝ) (W V F : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  gamma * weightedL1 W F + (rho / 2) * frobeniusNormSq (F - V)

theorem fMinObj_def {m n : ℕ} (gamma rho : ℝ) (W V F : Matrix (Fin m) (Fin n) ℝ) :
    fMinObj gamma rho W V F = gamma * weightedL1 W F + (rho / 2) * frobeniusNormSq (F - V) := rfl

private theorem trace_transpose_mul_add_frobenius {m n : ℕ} {rho : ℝ} (hrho : rho ≠ 0)
    (Theta D : Matrix (Fin m) (Fin n) ℝ) :
    (Thetaᵀ * D).trace + (rho / 2) * frobeniusNormSq D =
      (rho / 2) * frobeniusNormSq (D + rho⁻¹ • Theta) -
        (2 * rho)⁻¹ * frobeniusNormSq Theta := by
  have h1 := frobeniusNormSq_add_smul D Theta rho⁻¹
  have hcomm : (Thetaᵀ * D).trace = (Dᵀ * Theta).trace := by
    have htr : (Thetaᵀ * D)ᵀ = Dᵀ * Theta := by simp [Matrix.transpose_mul]
    rw [← Matrix.trace_transpose, htr]
  rw [h1, hcomm]
  have hr : (rho / 2) * (2 * rho⁻¹) = 1 := by field_simp [hrho]
  have hr2 : (rho / 2) * (rho⁻¹ ^ 2) = (2 * rho)⁻¹ := by field_simp [hrho]
  calc (Dᵀ * Theta).trace + (rho / 2) * frobeniusNormSq D
      = (rho / 2) * frobeniusNormSq D +
          ((rho / 2) * (2 * rho⁻¹)) * (Dᵀ * Theta).trace +
          ((rho / 2) * (rho⁻¹ ^ 2) - (2 * rho)⁻¹) * frobeniusNormSq Theta := by
            rw [hr, hr2]; ring
    _ = (rho / 2) * (frobeniusNormSq D + 2 * rho⁻¹ * (Dᵀ * Theta).trace +
          rho⁻¹ ^ 2 * frobeniusNormSq Theta) - (2 * rho)⁻¹ * frobeniusNormSq Theta := by ring

/-- Square-completion identity relating the augmented Lagrangian to `kMinObj` when `\rho \ne 0`. -/
theorem admmAugLagrangian_eq_kMinObj_add {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn) (tauO c gamma : ℝ) {rho : ℝ}
    (hrho : rho ≠ 0) (W K F Theta : Matrix (Fin m) (Fin n) ℝ) :
    admmAugLagrangian (N := N) wts T tauO c gamma rho W K F Theta =
      kMinObj (N := N) wts T tauO c rho (admmU rho F Theta) K +
        (gamma * weightedL1 W F - (2 * rho)⁻¹ * frobeniusNormSq Theta) := by
  have hdiff : (K - F) + rho⁻¹ • Theta = K - admmU rho F Theta := by
    simp only [admmU]
    abel
  have hsq := trace_transpose_mul_add_frobenius hrho Theta (K - F)
  rw [hdiff] at hsq
  simp only [admmAugLagrangian, kMinObj]
  linarith

/-- Square-completion identity relating the augmented Lagrangian to `fMinObj` when `\rho \ne 0`. -/
theorem admmAugLagrangian_eq_fMinObj_add {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn) (tauO c gamma : ℝ) {rho : ℝ}
    (hrho : rho ≠ 0) (W K F Theta : Matrix (Fin m) (Fin n) ℝ) :
    admmAugLagrangian (N := N) wts T tauO c gamma rho W K F Theta =
      fMinObj gamma rho W (admmV rho K Theta) F +
        (h2Cost (N := N) wts T K tauO c - (2 * rho)⁻¹ * frobeniusNormSq Theta) := by
  have hneg : -(K - F) + rho⁻¹ • (-Theta) = F - admmV rho K Theta := by
    simp only [admmV, smul_neg]
    abel
  have hsq := trace_transpose_mul_add_frobenius hrho (-Theta) (-(K - F))
  have hnorm_neg : frobeniusNormSq (-(K - F)) = frobeniusNormSq (K - F) := by
    simp only [frobeniusNormSq, Matrix.neg_apply, neg_sq]
  have hnorm_t : frobeniusNormSq (-Theta) = frobeniusNormSq Theta := by
    simp [frobeniusNormSq]
  have htr : ((-Theta)ᵀ * -(K - F)).trace = (Thetaᵀ * (K - F)).trace := by
    rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg]
  rw [hneg, hnorm_neg, hnorm_t, htr] at hsq
  simp only [admmAugLagrangian, fMinObj]
  linarith

end AugmentedLagrangian

/-! ### 3. Gradient and Directional Derivative of `kMinObj` -/

section KMinGradient

/-- Gradient of the `K`-min objective: `\nabla \Phi_1(K) = \nabla_K J(K) + \rho (K - U)`. -/
noncomputable def admmGradPhi1 {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) (tauO c rho : ℝ)
    (U : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  h2GradK (N := N) wts T K tauO c + rho • (K - U)

theorem admmGradPhi1_def {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) (tauO c rho : ℝ) (U : Matrix (Fin m) (Fin n) ℝ) :
    admmGradPhi1 (N := N) wts T K tauO c rho U =
      h2GradK (N := N) wts T K tauO c + rho • (K - U) := rfl

/-- Half-gradient `((G L N_d) \circ \mathcal{I}_d + (G L N_o) \circ \mathcal{I}_o) +
\frac{\rho}{2} (K - U)` appearing in the first-order optimality condition. -/
noncomputable def admmHalfGradPhi1 {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) (tauO c rho : ℝ)
    (U : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  let G := gradientG (N := N) wts T K tauO c
  let L := lyapunovL (N := N) plant T K tauO c
  ((G * L * ndMat N n c) ⊙ interLayerMask T + (G * L * noMat N n) ⊙ intraLayerMask T) +
    (rho / 2) • (K - U)

theorem admmHalfGradPhi1_def {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) (tauO c rho : ℝ) (U : Matrix (Fin m) (Fin n) ℝ) :
    admmHalfGradPhi1 (N := N) wts T K tauO c rho U =
      ((gradientG (N := N) wts T K tauO c * lyapunovL (N := N) plant T K tauO c *
          ndMat N n c) ⊙ interLayerMask T +
        (gradientG (N := N) wts T K tauO c * lyapunovL (N := N) plant T K tauO c *
          noMat N n) ⊙ intraLayerMask T) +
      (rho / 2) • (K - U) := rfl

theorem admmGradPhi1_eq_two_smul_half {N n m r ncn : ℕ} [NeZero N] {plant : CpsPlant n m r}
    (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    (K : Matrix (Fin m) (Fin n) ℝ) (tauO c rho : ℝ) (U : Matrix (Fin m) (Fin n) ℝ) :
    admmGradPhi1 (N := N) wts T K tauO c rho U =
      (2 : ℝ) • admmHalfGradPhi1 (N := N) wts T K tauO c rho U := by
  ext i j
  simp only [admmGradPhi1, admmHalfGradPhi1, h2GradK_def, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, Matrix.hadamard_apply, nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  ring

/-- Directional derivative of `K \mapsto \Phi_1(K)` along `dK` at a stabilizing tuple. -/
theorem hasDerivAt_kMinObj_dir {N n m r ncn : ℕ} [NeZero N]
    {plant : CpsPlant n m r} (wts : LqrWeights plant) (T : CyberTopology n m ncn)
    {K : Matrix (Fin m) (Fin n) ℝ} {tauO c : ℝ}
    (hAcl : (closedLoopMat (N := N) plant T K tauO c).IsHurwitzStable)
    (rho : ℝ) (U dK : Matrix (Fin m) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ ↦ kMinObj (N := N) wts T tauO c rho U (K + t • dK))
      (dKᵀ * admmGradPhi1 (N := N) wts T K tauO c rho U).trace 0 := by
  have hJ := h2Cost_hasDerivAt_K wts T hAcl dK
  have hnorm : HasDerivAt (fun t : ℝ ↦ (rho / 2) * frobeniusNormSq (K + t • dK - U))
      (dKᵀ * (rho • (K - U))).trace 0 := by
    have heq : (fun t : ℝ ↦ (rho / 2) * frobeniusNormSq (K + t • dK - U)) =
        fun t : ℝ ↦ (rho / 2) * frobeniusNormSq (K - U) +
          t * (dKᵀ * (rho • (K - U))).trace + t ^ 2 * ((rho / 2) * frobeniusNormSq dK) := by
      ext t
      have hsub : K + t • dK - U = (K - U) + t • dK := by abel
      rw [hsub, frobeniusNormSq_add_smul]
      simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      ring
    rw [heq]
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2 * ((rho / 2) * frobeniusNormSq dK)) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const ((rho / 2) * frobeniusNormSq dK)
    simpa using
      ((hasDerivAt_const (0 : ℝ) ((rho / 2) * frobeniusNormSq (K - U))).fun_add
        ((hasDerivAt_id (0 : ℝ)).mul_const (dKᵀ * (rho • (K - U))).trace)).fun_add hpow
  have hadd := hJ.fun_add hnorm
  simpa only [kMinObj, admmGradPhi1, Matrix.mul_add, Matrix.trace_add] using hadd

end KMinGradient

end Papers.arxiv_2102_02403
