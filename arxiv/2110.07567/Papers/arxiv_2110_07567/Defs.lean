module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Liu, Yuanshao Zhu, James J. Q. Yu,
   "Resource-constrained Federated Edge Learning with Heterogeneous Data: Formulation and
   Analysis", arXiv:2110.07567, https://arxiv.org/abs/2110.07567. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import CslibFrontier.MachineLearning.LossMinimization.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Resource-Constrained Federated Edge Learning (arXiv:2110.07567)

Core mathematical definitions and algorithmic constructions from Yi Liu, Yuanshao Zhu, and
James J. Q. Yu, *"Resource-constrained Federated Edge Learning with Heterogeneous Data:
Formulation and Analysis"* (`arXiv:2110.07567`), formalized in Lean 4 on canonical `Mathlib`
and `CslibFrontier` carriers (`EuclideanSpace ℝ (Fin d)`, Loewner-ordered matrices
`Matrix (Fin d) (Fin d) ℝ`, `gradient`, `LipschitzWith`, `PMF`, and
`Cslib.MachineLearning.empiricalRisk`).

## Main definitions

- `clientObjective`, `federatedObjective`, `distributedNewtonStep` (§3.1–3.2, Eqs. (1)–(2))
- `ovaPredict`, `fedOVAAggregate`, `fedOVARound` (§3.3, §4.2, Algorithm 2, Eq. (11))
- `ggnBatchApprox`, `fimBatchApprox`, `diagFimBatchApprox` (§4.1, Eqs. (7)–(9), Algorithm 1)
- `bfgsHessianStep`, `bfgsInvStep`, `lbfgsHessian`, `lbfgsInv`, `lbfgsTwoLoop`,
  `lbfgsMemoryWindow` (Algorithm 1, Eq. (23))
- `IsSmooth`, `SpectralBounds`, `CurvaturePairCondition` (Assumptions 1–6)
- `Batch`, `batchGrad`, `fullObjective`, `samplingFactor`, `optGradNoise`
- `pmfExpect`, `pmfExpectVec`, `trajExpect`, `qnIterate`, `fimLBFGSIterate`, `ValidCommParams`
-/

public section

namespace Papers.arxiv_2110_07567

open scoped BigOperators RealInnerProductSpace Matrix MatrixOrder NNReal

/-! ### 1. Federated Empirical Risk & Distributed Newton Step (§3.1–3.2) -/

/-- Local client empirical risk objective `F_k(ω) = (1 / n_k) ∑_{i=1}^{n_k} ℓ_i(ω)`
(`main.tex:204-212`, Eq. (1)). -/
public noncomputable def clientObjective {n_k d : ℕ}
    (loss : Fin n_k → EuclideanSpace ℝ (Fin d) → ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (n_k : ℝ)⁻¹ * ∑ i : Fin n_k, loss i w

/-- Exact correspondence between `clientObjective` and `Cslib.MachineLearning.empiricalRisk`. -/
public theorem clientObjective_eq_empiricalRisk {n_k d : ℕ}
    (loss : Fin n_k → EuclideanSpace ℝ (Fin d) → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    clientObjective loss w =
      Cslib.MachineLearning.empiricalRisk (fun w' i ↦ loss i w') (fun i ↦ i) w := by
  rw [clientObjective, Cslib.MachineLearning.empiricalRisk_eq_sum_div, div_eq_inv_mul]

/-- Server-side weighted federated empirical risk `f(ω) = ∑_{k=1}^K (n_k / n) F_k(ω)`
(`main.tex:210-212`, Eq. (1)). -/
public noncomputable def federatedObjective {K d : ℕ} (weights : Fin K → ℕ) (totalN : ℕ)
    (F : Fin K → EuclideanSpace ℝ (Fin d) → ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin K, ((weights k : ℝ) / (totalN : ℝ)) * F k w

/-- When each client has `weights k > 0` samples and `totalN = ∑ k, weights k`, the weighted
federated objective equals the unweighted global average across all client samples. -/
public theorem federatedObjective_eq_global_average {K d : ℕ} (weights : Fin K → ℕ)
    (loss : (k : Fin K) → Fin (weights k) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hpos : ∀ k, 0 < weights k) (w : EuclideanSpace ℝ (Fin d)) :
    federatedObjective weights (∑ k, weights k)
      (fun k ↦ clientObjective (loss k)) w =
      ((∑ k, weights k : ℕ) : ℝ)⁻¹ * ∑ k : Fin K, ∑ i : Fin (weights k), loss k i w := by
  unfold federatedObjective clientObjective
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hwk : (weights k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (hpos k))
  field_simp [hwk]

/-- Distributed Newton update `ω_{t+1} = ω_t - H_t⁻¹ g_t` (`main.tex:218-223`, Eq. (2)). -/
public noncomputable def distributedNewtonStep {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (g w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  w - Matrix.toEuclideanLin H⁻¹ g

/-! ### 2. One-vs-All (OVA) & FedOVA Training Scheme (§3.3, §4.2, Algorithm 2) -/

private noncomputable def argmaxFinAux {n : ℕ} (scores : Fin n → ℝ) :
    (k : ℕ) → k < n → Fin n
  | 0, h0 => ⟨0, h0⟩
  | k + 1, hk =>
    let best := argmaxFinAux scores k (Nat.lt_of_succ_lt hk)
    if scores best ≤ scores ⟨k + 1, hk⟩ then ⟨k + 1, hk⟩ else best

private theorem argmaxFinAux_spec {n : ℕ} (scores : Fin n → ℝ) :
    ∀ (k : ℕ) (hk : k < n) (j : Fin n), j.1 ≤ k →
      scores j ≤ scores (argmaxFinAux scores k hk)
  | 0, h0, j, hj => by
    have hj0 : j = ⟨0, h0⟩ := Fin.ext (Nat.le_zero.mp hj)
    simp [argmaxFinAux, hj0]
  | k + 1, hk, j, hj => by
    simp only [argmaxFinAux]
    split_ifs with hcmp
    · rcases Nat.lt_or_eq_of_le hj with hlt | heq
      · exact le_trans (argmaxFinAux_spec scores k (Nat.lt_of_succ_lt hk) j
          (Nat.lt_succ_iff.mp hlt)) hcmp
      · have hjeq : j = ⟨k + 1, hk⟩ := Fin.ext heq
        simp [hjeq]
    · rcases Nat.lt_or_eq_of_le hj with hlt | heq
      · exact argmaxFinAux_spec scores k (Nat.lt_of_succ_lt hk) j (Nat.lt_succ_iff.mp hlt)
      · have hjeq : j = ⟨k + 1, hk⟩ := Fin.ext heq
        rw [hjeq]
        exact le_of_not_ge hcmp

/-- One-vs-All (OVA) multi-class prediction selecting the class `i ∈ Fin n` with maximum
binary classifier confidence `f_i(x)` (`main.tex:235-237`, Eq. (4)). -/
public noncomputable def ovaPredict {n : ℕ} (hn : 0 < n) (scores : Fin n → ℝ) : Fin n :=
  argmaxFinAux scores (n - 1) (Nat.sub_lt hn Nat.one_pos)

/-- Optimality of `ovaPredict`: every class score is bounded above by the predicted class score. -/
public theorem ovaPredict_spec {n : ℕ} (hn : 0 < n) (scores : Fin n → ℝ) (j : Fin n) :
    scores j ≤ scores (ovaPredict hn scores) := by
  exact argmaxFinAux_spec scores (n - 1) (Nat.sub_lt hn Nat.one_pos) j (Nat.le_sub_one_of_lt j.2)

/-- FedOVA group aggregation `ω_{t+1}^i = (1 / |P_t^i|) ∑_{k ∈ P_t^i} ω_t^{i,k}`
(`main.tex:400-402`, Eq. (11)). -/
public noncomputable def fedOVAAggregate {K d : ℕ} (group : Finset (Fin K))
    (localModels : Fin K → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((group.card : ℝ))⁻¹ • ∑ k ∈ group, localModels k

/-- Aggregating identical client parameters over a nonempty group returns that parameter. -/
public theorem fedOVAAggregate_const {K d : ℕ} {group : Finset (Fin K)} (hgroup : group.Nonempty)
    (w : EuclideanSpace ℝ (Fin d)) :
    fedOVAAggregate group (fun _ ↦ w) = w := by
  unfold fedOVAAggregate
  rw [Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hcard : (group.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hgroup)
  rw [inv_mul_cancel₀ hcard, one_smul]

/-- FedOVA asynchronous class-wise aggregation across `n` independent binary classifiers
(Algorithm 2, `main.tex:354-403`). -/
public noncomputable def fedOVARound {n K d : ℕ} (groups : Fin n → Finset (Fin K))
    (localModels : Fin n → Fin K → EuclideanSpace ℝ (Fin d)) :
    Fin n → EuclideanSpace ℝ (Fin d) :=
  fun i ↦ fedOVAAggregate (groups i) (localModels i)

/-- Independence of FedOVA binary classifiers: updating local parameters of class `j ≠ i`
leaves the aggregated global model for class `i` invariant (§4.2 Remark, `main.tex:409`). -/
public theorem fedOVARound_indep {n K d : ℕ} (groups : Fin n → Finset (Fin K))
    (localModels localModels' : Fin n → Fin K → EuclideanSpace ℝ (Fin d))
    (i : Fin n) (hagree : ∀ k ∈ groups i, localModels i k = localModels' i k) :
    fedOVARound groups localModels i = fedOVARound groups localModels' i := by
  unfold fedOVARound fedOVAAggregate
  congr 1
  exact Finset.sum_congr rfl fun k hk ↦ hagree k hk

/-! ### 3. GGN & FIM Hessian Approximations (§4.1, Eqs. (7)–(9), Algorithm 1) -/

/-- Generalized Gauss–Newton (GGN) stochastic batch Hessian approximation
`ℬ_t^{S} = (1 / |S|) ∑_{i ∈ S} J_iᵀ H_i J_i` (`main.tex:303-305`, Eq. (8)). -/
public noncomputable def ggnBatchApprox {m d p : ℕ} (S : Finset (Fin m))
    (J : Fin m → Matrix (Fin p) (Fin d) ℝ) (H : Fin m → Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ((S.card : ℝ))⁻¹ • ∑ i ∈ S, (J i)ᵀ * H i * J i

/-- Fisher Information Matrix (FIM) stochastic batch Hessian approximation
`ℬ_t^{S} = (1 / |S|) ∑_{i ∈ S} J_iᵀ (g_i g_iᵀ) J_i` (`main.tex:309-311`, Eq. (9)). -/
public noncomputable def fimBatchApprox {m d p : ℕ} (S : Finset (Fin m))
    (J : Fin m → Matrix (Fin p) (Fin d) ℝ) (g : Fin m → Fin p → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ggnBatchApprox S J (fun i ↦ Matrix.vecMulVec (g i) (g i))

/-- Diagonalized FIM batch Hessian approximation using `Γ = diag(g_i g_iᵀ)`
(`main.tex:315, 346`, Algorithm 1). -/
public noncomputable def diagFimBatchApprox {m d p : ℕ} (S : Finset (Fin m))
    (J : Fin m → Matrix (Fin p) (Fin d) ℝ) (g : Fin m → Fin p → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  ggnBatchApprox S J (fun i ↦ Matrix.diagonal (fun r ↦ g i r * g i r))

/-- The FIM batch Hessian approximation `fimBatchApprox` is always positive semidefinite. -/
public theorem fimBatchApprox_posSemidef {m d p : ℕ} (S : Finset (Fin m))
    (J : Fin m → Matrix (Fin p) (Fin d) ℝ) (g : Fin m → Fin p → ℝ) :
    (fimBatchApprox S J g).PosSemidef := by
  unfold fimBatchApprox ggnBatchApprox
  have hinv : (0 : ℝ) ≤ ((S.card : ℝ))⁻¹ := by positivity
  refine Matrix.PosSemidef.smul ?_ hinv
  refine Matrix.posSemidef_sum S fun i _ ↦ ?_
  have houter : (Matrix.vecMulVec (g i) (g i)).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star (g i)
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    houter.conjTranspose_mul_mul_same (J i)

/-- The diagonalized FIM batch approximation `diagFimBatchApprox` is always positive
semidefinite. -/
public theorem diagFimBatchApprox_posSemidef {m d p : ℕ} (S : Finset (Fin m))
    (J : Fin m → Matrix (Fin p) (Fin d) ℝ) (g : Fin m → Fin p → ℝ) :
    (diagFimBatchApprox S J g).PosSemidef := by
  unfold diagFimBatchApprox ggnBatchApprox
  have hinv : (0 : ℝ) ≤ ((S.card : ℝ))⁻¹ := by positivity
  refine Matrix.PosSemidef.smul ?_ hinv
  refine Matrix.posSemidef_sum S fun i _ ↦ ?_
  have hdiag : (Matrix.diagonal (fun r ↦ g i r * g i r)).PosSemidef :=
    Matrix.PosSemidef.diagonal fun r ↦ mul_self_nonneg (g i r)
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hdiag.conjTranspose_mul_mul_same (J i)

/-! ### 4. BFGS / L-BFGS Updates, Two-Loop Recursion & Memory Window (Algorithm 1, Eq. (23)) -/

/-- Single primal BFGS Hessian approximation update
`ℋ' = ℋ - (ℋ s)(ℋ s)ᵀ / (sᵀ ℋ s) + (y yᵀ) / (yᵀ s)` (`main.tex:769`, Eq. (23)). -/
public noncomputable def bfgsHessianStep {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (s y : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  let Hs : Fin d → ℝ := H *ᵥ s.ofLp
  H - (s.ofLp ⬝ᵥ Hs)⁻¹ • Matrix.vecMulVec Hs Hs +
    (y.ofLp ⬝ᵥ s.ofLp)⁻¹ • Matrix.vecMulVec y.ofLp y.ofLp

/-- Explicit formula for `bfgsHessianStep`. -/
public theorem bfgsHessianStep_eq {d : ℕ} (H : Matrix (Fin d) (Fin d) ℝ)
    (s y : EuclideanSpace ℝ (Fin d)) :
    bfgsHessianStep H s y =
      H - (s.ofLp ⬝ᵥ (H *ᵥ s.ofLp))⁻¹ • Matrix.vecMulVec (H *ᵥ s.ofLp) (H *ᵥ s.ofLp) +
        (y.ofLp ⬝ᵥ s.ofLp)⁻¹ • Matrix.vecMulVec y.ofLp y.ofLp := by
  unfold bfgsHessianStep
  rfl

/-- Single inverse BFGS update `B' = (I - ρ s yᵀ) B (I - ρ y sᵀ) + ρ s sᵀ` with
`ρ = (yᵀ s)⁻¹`. -/
public noncomputable def bfgsInvStep {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (s y : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  let ρ : ℝ := (y.ofLp ⬝ᵥ s.ofLp)⁻¹
  let V : Matrix (Fin d) (Fin d) ℝ := 1 - ρ • Matrix.vecMulVec s.ofLp y.ofLp
  V * B * Vᵀ + ρ • Matrix.vecMulVec s.ofLp s.ofLp

/-- Explicit formula for `bfgsInvStep`. -/
public theorem bfgsInvStep_eq {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ)
    (s y : EuclideanSpace ℝ (Fin d)) :
    bfgsInvStep B s y =
      (1 - (y.ofLp ⬝ᵥ s.ofLp)⁻¹ • Matrix.vecMulVec s.ofLp y.ofLp) * B *
        (1 - (y.ofLp ⬝ᵥ s.ofLp)⁻¹ • Matrix.vecMulVec s.ofLp y.ofLp)ᵀ +
        (y.ofLp ⬝ᵥ s.ofLp)⁻¹ • Matrix.vecMulVec s.ofLp s.ofLp := by
  unfold bfgsInvStep
  rfl

/-- Limited-memory primal BFGS Hessian approximation obtained by iteratively applying
`bfgsHessianStep` to a list of curvature pairs ordered oldest-to-newest (`main.tex:767-770`,
Eq. (23)). -/
public noncomputable def lbfgsHessian {d : ℕ} (H0 : Matrix (Fin d) (Fin d) ℝ)
    (pairs : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    Matrix (Fin d) (Fin d) ℝ :=
  pairs.foldl (fun H p ↦ bfgsHessianStep H p.1 p.2) H0

@[simp]
public theorem lbfgsHessian_nil {d : ℕ} (H0 : Matrix (Fin d) (Fin d) ℝ) :
    lbfgsHessian H0 [] = H0 := by
  unfold lbfgsHessian
  rfl

@[simp]
public theorem lbfgsHessian_cons {d : ℕ} (H0 : Matrix (Fin d) (Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (ps : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    lbfgsHessian H0 (p :: ps) = lbfgsHessian (bfgsHessianStep H0 p.1 p.2) ps := by
  unfold lbfgsHessian
  rfl

public theorem lbfgsHessian_concat {d : ℕ} (H0 : Matrix (Fin d) (Fin d) ℝ)
    (ps : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    lbfgsHessian H0 (ps ++ [p]) = bfgsHessianStep (lbfgsHessian H0 ps) p.1 p.2 := by
  simp [lbfgsHessian, List.foldl_append]

/-- Limited-memory inverse BFGS approximation `𝐇_t` obtained by iteratively applying
`bfgsInvStep` to a list of curvature pairs ordered oldest-to-newest (Algorithm 1). -/
public noncomputable def lbfgsInv {d : ℕ} (B0 : Matrix (Fin d) (Fin d) ℝ)
    (pairs : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    Matrix (Fin d) (Fin d) ℝ :=
  pairs.foldl (fun B p ↦ bfgsInvStep B p.1 p.2) B0

@[simp]
public theorem lbfgsInv_nil {d : ℕ} (B0 : Matrix (Fin d) (Fin d) ℝ) :
    lbfgsInv B0 [] = B0 := by
  unfold lbfgsInv
  rfl

@[simp]
public theorem lbfgsInv_cons {d : ℕ} (B0 : Matrix (Fin d) (Fin d) ℝ)
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))
    (ps : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))) :
    lbfgsInv B0 (p :: ps) = lbfgsInv (bfgsInvStep B0 p.1 p.2) ps := by
  unfold lbfgsInv
  rfl

public theorem lbfgsInv_concat {d : ℕ} (B0 : Matrix (Fin d) (Fin d) ℝ)
    (ps : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :
    lbfgsInv B0 (ps ++ [p]) = bfgsInvStep (lbfgsInv B0 ps) p.1 p.2 := by
  simp [lbfgsInv, List.foldl_append]

/-- Auxiliary two-loop recursion consuming curvature pairs from newest to oldest. -/
public noncomputable def lbfgsTwoLoopRev {d : ℕ} (B0 : Matrix (Fin d) (Fin d) ℝ) :
    List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)
  | [], q => Matrix.toEuclideanLin B0 q
  | (s, y) :: rest, q =>
    let ρ : ℝ := (⟪y, s⟫)⁻¹
    let α : ℝ := ρ * ⟪s, q⟫
    let q' : EuclideanSpace ℝ (Fin d) := q - α • y
    let r' : EuclideanSpace ℝ (Fin d) := lbfgsTwoLoopRev B0 rest q'
    let β : ℝ := ρ * ⟪y, r'⟫
    r' + (α - β) • s

@[simp]
public theorem lbfgsTwoLoopRev_nil {d : ℕ} (B0 : Matrix (Fin d) (Fin d) ℝ)
    (q : EuclideanSpace ℝ (Fin d)) :
    lbfgsTwoLoopRev B0 [] q = Matrix.toEuclideanLin B0 q := by
  unfold lbfgsTwoLoopRev
  rfl

@[simp]
public theorem lbfgsTwoLoopRev_cons {d : ℕ} (B0 : Matrix (Fin d) (Fin d) ℝ)
    (s y : EuclideanSpace ℝ (Fin d))
    (rest : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d)) :
    lbfgsTwoLoopRev B0 ((s, y) :: rest) q =
      let ρ := (⟪y, s⟫)⁻¹
      let α := ρ * ⟪s, q⟫
      let r' := lbfgsTwoLoopRev B0 rest (q - α • y)
      let β := ρ * ⟪y, r'⟫
      r' + (α - β) • s := by
  rfl

/-- Two-loop L-BFGS recursion computing `𝐇_t q` without forming `𝐇_t` explicitly, given
curvature pairs ordered oldest-to-newest (Algorithm 1 line 6, `main.tex:330`). -/
public noncomputable def lbfgsTwoLoop {d : ℕ} (B0 : Matrix (Fin d) (Fin d) ℝ)
    (pairs : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  lbfgsTwoLoopRev B0 pairs.reverse q

public theorem lbfgsTwoLoop_eq_rev {d : ℕ} (B0 : Matrix (Fin d) (Fin d) ℝ)
    (pairs : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (q : EuclideanSpace ℝ (Fin d)) :
    lbfgsTwoLoop B0 pairs q = lbfgsTwoLoopRev B0 pairs.reverse q := by
  unfold lbfgsTwoLoop
  rfl

/-- Sliding memory window retaining at most the last `m` curvature pairs
(Algorithm 1 lines 9–13, `main.tex:333-337`). -/
public def lbfgsMemoryWindow {α : Type*} (m : ℕ) (history : List α) : List α :=
  history.drop (history.length - m)

public theorem lbfgsMemoryWindow_length_le {α : Type*} (m : ℕ) (history : List α) :
    (lbfgsMemoryWindow m history).length ≤ m := by
  unfold lbfgsMemoryWindow
  rw [List.length_drop]
  omega

public theorem lbfgsMemoryWindow_mem {α : Type*} {m : ℕ} {history : List α} {x : α}
    (hx : x ∈ lbfgsMemoryWindow m history) : x ∈ history :=
  List.mem_of_mem_drop hx

/-! ### 5. Smoothness, Spectral Bounds & Curvature Predicates (Assumptions 1–6) -/

/-- `Λ`-smoothness of `f : ℝ^d → ℝ`: `f` is differentiable everywhere with `Λ`-Lipschitz
gradient (`main.tex:424-427`, Eq. (12)). -/
public def IsSmooth {d : ℕ} (Λ : ℝ≥0) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Differentiable ℝ f ∧ LipschitzWith Λ (gradient f)

/-- Characterization of `IsSmooth` without simp-unfolding. -/
public theorem isSmooth_iff {d : ℕ} {Λ : ℝ≥0} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsSmooth Λ f ↔ Differentiable ℝ f ∧ LipschitzWith Λ (gradient f) := by
  unfold IsSmooth
  rfl

/-- Two-sided Loewner spectral bounds `θ₁ I ≤ M ≤ θ₂ I` for a symmetric matrix
`M ∈ ℝ^{d × d}` (Assumptions 1, 3 and Lemmas 1, 2, `main.tex:438, 457, 478, 503`). -/
public def SpectralBounds {d : ℕ} (θ₁ θ₂ : ℝ) (M : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  M.IsHermitian ∧ θ₁ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ M ∧
    M ≤ θ₂ • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Characterization of `SpectralBounds` without simp-unfolding. -/
public theorem spectralBounds_iff {d : ℕ} {θ₁ θ₂ : ℝ} {M : Matrix (Fin d) (Fin d) ℝ} :
    SpectralBounds θ₁ θ₂ M ↔
      M.IsHermitian ∧ θ₁ • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ M ∧
        M ≤ θ₂ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  unfold SpectralBounds
  rfl

/-- Positive curvature bounds `λ ‖s‖² ≤ ⟨y, s⟩` and `‖y‖² ≤ L ⟨y, s⟩` for a non-zero
curvature pair `(s, y)` (`main.tex:776-815`). -/
public def CurvaturePairCondition {d : ℕ} (lam L : ℝ)
    (s y : EuclideanSpace ℝ (Fin d)) : Prop :=
  s ≠ 0 ∧ lam * ‖s‖ ^ 2 ≤ ⟪y, s⟫ ∧ ‖y‖ ^ 2 ≤ L * ⟪y, s⟫

/-- Characterization of `CurvaturePairCondition` without simp-unfolding. -/
public theorem curvaturePairCondition_iff {d : ℕ} {lam L : ℝ}
    {s y : EuclideanSpace ℝ (Fin d)} :
    CurvaturePairCondition lam L s y ↔
      s ≠ 0 ∧ lam * ‖s‖ ^ 2 ≤ ⟪y, s⟫ ∧ ‖y‖ ^ 2 ≤ L * ⟪y, s⟫ := by
  unfold CurvaturePairCondition
  rfl

/-! ### 6. Finite-Sum Batches, Sampling Factor & Stochastic Trajectories -/

/-- Mini-batch of fixed cardinality `b` drawn without replacement from `Fin n`. -/
public abbrev Batch (n b : ℕ) := { S : Finset (Fin n) // S.card = b }

/-- Global finite-sum objective `f(ω) = (1 / n) ∑_{i=1}^n f_i(ω)`. -/
public noncomputable def fullObjective {n d : ℕ}
    (f_i : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (w : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ((n : ℝ))⁻¹ * ∑ i : Fin n, f_i i w

/-- Pointwise formula for `fullObjective`. -/
public theorem fullObjective_apply {n d : ℕ}
    (f_i : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (w : EuclideanSpace ℝ (Fin d)) :
    fullObjective f_i w = ((n : ℝ))⁻¹ * ∑ i : Fin n, f_i i w := by
  unfold fullObjective
  rfl

/-- Stochastic mini-batch gradient `∇ f^S(ω) = (1 / b) ∑_{i ∈ S} ∇ f_i(ω)`. -/
public noncomputable def batchGrad {n b d : ℕ}
    (f_i : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (S : Batch n b)
    (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ((b : ℝ))⁻¹ • ∑ i ∈ S.1, gradient (f_i i) w

/-- Pointwise formula for `batchGrad`. -/
public theorem batchGrad_apply {n b d : ℕ}
    (f_i : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (S : Batch n b)
    (w : EuclideanSpace ℝ (Fin d)) :
    batchGrad f_i S w = ((b : ℝ))⁻¹ • ∑ i ∈ S.1, gradient (f_i i) w := by
  unfold batchGrad
  rfl

/-- Sampling-without-replacement variance factor `β(b) = (n - b) / (b (n - 1))`
(Theorem 1, `main.tex:469`). -/
public noncomputable def samplingFactor (n b : ℕ) : ℝ :=
  ((n : ℝ) - (b : ℝ)) / ((b : ℝ) * ((n : ℝ) - 1))

/-- Explicit formula for `samplingFactor`. -/
public theorem samplingFactor_eq (n b : ℕ) :
    samplingFactor n b = ((n : ℝ) - (b : ℝ)) / ((b : ℝ) * ((n : ℝ) - 1)) := by
  unfold samplingFactor
  rfl

/-- Nonnegativity of `samplingFactor n b` for `2 ≤ n` and `1 ≤ b ≤ n`. -/
public theorem samplingFactor_nonneg {n b : ℕ} (hn : 2 ≤ n) (hb1 : 1 ≤ b) (hbn : b ≤ n) :
    0 ≤ samplingFactor n b := by
  unfold samplingFactor
  have hnum : (0 : ℝ) ≤ (n : ℝ) - (b : ℝ) := by
    have : (b : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hbn
    linarith
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hb1)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  exact div_nonneg hnum (le_of_lt (mul_pos hbpos hn1))

/-- Upper bound `samplingFactor n b ≤ 1` for `2 ≤ n` and `1 ≤ b`. -/
public theorem samplingFactor_le_one {n b : ℕ} (hn : 2 ≤ n) (hb1 : 1 ≤ b) :
    samplingFactor n b ≤ 1 := by
  unfold samplingFactor
  have hbpos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hb1)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    linarith
  rw [div_le_one (mul_pos hbpos hn1)]
  have hb1' : (1 : ℝ) ≤ (b : ℝ) := Nat.one_le_cast.mpr hb1
  have hn2' : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  nlinarith

/-- Gradient heterogeneity constant `N = 2 𝔼_i[‖∇ f_i(ω^*)‖²]` at a minimizer `ω^*`
(Theorem 1, `main.tex:469`). -/
public noncomputable def optGradNoise {n d : ℕ}
    (f_i : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (wStar : EuclideanSpace ℝ (Fin d)) : ℝ :=
  2 * (((n : ℝ))⁻¹ * ∑ i : Fin n, ‖gradient (f_i i) wStar‖ ^ 2)

/-- Explicit formula for `optGradNoise`. -/
public theorem optGradNoise_eq {n d : ℕ}
    (f_i : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (wStar : EuclideanSpace ℝ (Fin d)) :
    optGradNoise f_i wStar = 2 * (((n : ℝ))⁻¹ * ∑ i : Fin n, ‖gradient (f_i i) wStar‖ ^ 2) := by
  unfold optGradNoise
  rfl

/-- Nonnegativity of `optGradNoise`. -/
public theorem optGradNoise_nonneg {n d : ℕ}
    (f_i : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (wStar : EuclideanSpace ℝ (Fin d)) :
    0 ≤ optGradNoise f_i wStar := by
  unfold optGradNoise
  positivity

/-- Scalar expectation with respect to a `PMF` on a finite sample space. -/
public noncomputable def pmfExpect {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (φ : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, (μ ω).toReal * φ ω

/-- Sum formula for `pmfExpect`. -/
public theorem pmfExpect_eq_sum {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (φ : Ω → ℝ) :
    pmfExpect μ φ = ∑ ω : Ω, (μ ω).toReal * φ ω := by
  unfold pmfExpect
  rfl

/-- Vector expectation with respect to a `PMF` on a finite sample space. -/
public noncomputable def pmfExpectVec {Ω : Type*} [Fintype Ω] {d : ℕ} (μ : PMF Ω)
    (φ : Ω → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ ω : Ω, (μ ω).toReal • φ ω

/-- Sum formula for `pmfExpectVec`. -/
public theorem pmfExpectVec_eq_sum {Ω : Type*} [Fintype Ω] {d : ℕ} (μ : PMF Ω)
    (φ : Ω → EuclideanSpace ℝ (Fin d)) :
    pmfExpectVec μ φ = ∑ ω : Ω, (μ ω).toReal • φ ω := by
  unfold pmfExpectVec
  rfl

/-- The real PMF weights sum to `1` on a finite sample space. -/
public theorem sum_pmf_toReal {Ω : Type*} [Fintype Ω] (μ : PMF Ω) :
    ∑ ω : Ω, (μ ω).toReal = 1 := by
  have htsum : ∑' ω : Ω, μ ω = 1 := μ.tsum_coe
  rw [tsum_fintype] at htsum
  have hne : ∀ ω ∈ (Finset.univ : Finset Ω), μ ω ≠ ⊤ := fun ω _ ↦ μ.apply_ne_top ω
  have hreal := ENNReal.toReal_sum hne
  rw [htsum, ENNReal.toReal_one] at hreal
  exact hreal.symm

public theorem pmfExpect_const {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (c : ℝ) :
    pmfExpect μ (fun _ ↦ c) = c := by
  unfold pmfExpect
  rw [← Finset.sum_mul, sum_pmf_toReal, one_mul]

public theorem pmfExpectVec_const {Ω : Type*} [Fintype Ω] {d : ℕ} (μ : PMF Ω)
    (v : EuclideanSpace ℝ (Fin d)) :
    pmfExpectVec μ (fun _ ↦ v) = v := by
  unfold pmfExpectVec
  rw [← Finset.sum_smul, sum_pmf_toReal, one_smul]

public theorem pmfExpect_add {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (φ ψ : Ω → ℝ) :
    pmfExpect μ (fun ω ↦ φ ω + ψ ω) = pmfExpect μ φ + pmfExpect μ ψ := by
  unfold pmfExpect
  simp only [mul_add, Finset.sum_add_distrib]

public theorem pmfExpect_sub {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (φ ψ : Ω → ℝ) :
    pmfExpect μ (fun ω ↦ φ ω - ψ ω) = pmfExpect μ φ - pmfExpect μ ψ := by
  unfold pmfExpect
  simp only [mul_sub, Finset.sum_sub_distrib]

public theorem pmfExpect_const_mul {Ω : Type*} [Fintype Ω] (μ : PMF Ω) (c : ℝ) (φ : Ω → ℝ) :
    pmfExpect μ (fun ω ↦ c * φ ω) = c * pmfExpect μ φ := by
  unfold pmfExpect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  ring

public theorem pmfExpect_mono {Ω : Type*} [Fintype Ω] (μ : PMF Ω) {φ ψ : Ω → ℝ}
    (h : ∀ ω, φ ω ≤ ψ ω) : pmfExpect μ φ ≤ pmfExpect μ ψ := by
  unfold pmfExpect
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (h ω) ENNReal.toReal_nonneg

public theorem pmfExpect_inner_right {Ω : Type*} [Fintype Ω] {d : ℕ} (μ : PMF Ω)
    (v : EuclideanSpace ℝ (Fin d)) (φ : Ω → EuclideanSpace ℝ (Fin d)) :
    pmfExpect μ (fun ω ↦ ⟪v, φ ω⟫) = ⟪v, pmfExpectVec μ φ⟫ := by
  unfold pmfExpect pmfExpectVec
  rw [inner_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [real_inner_smul_right]

public theorem pmfExpect_inner_linear {Ω : Type*} [Fintype Ω] {d : ℕ} (μ : PMF Ω)
    (v : EuclideanSpace ℝ (Fin d)) (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (φ : Ω → EuclideanSpace ℝ (Fin d)) :
    pmfExpect μ (fun ω ↦ ⟪v, T (φ ω)⟫) = ⟪v, T (pmfExpectVec μ φ)⟫ := by
  unfold pmfExpect pmfExpectVec
  rw [map_sum, inner_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  rw [map_smul, real_inner_smul_right]

/-- Product weight `∏_{k < t} μ(S_k)` of an i.i.d. trajectory of `t` batches. -/
public noncomputable def trajWeight {Ω : Type*} (μ : PMF Ω) {t : ℕ}
    (traj : Fin t → Ω) : ℝ :=
  ∏ k : Fin t, (μ (traj k)).toReal

public theorem trajWeight_nonneg {Ω : Type*} (μ : PMF Ω) {t : ℕ}
    (traj : Fin t → Ω) : 0 ≤ trajWeight μ traj :=
  Finset.prod_nonneg fun _ _ ↦ ENNReal.toReal_nonneg

/-- Expectation over an i.i.d. trajectory `Fin t → Ω` of length `t`. -/
public noncomputable def trajExpect {Ω : Type*} [Fintype Ω] (μ : PMF Ω) {t : ℕ}
    (φ : (Fin t → Ω) → ℝ) : ℝ :=
  ∑ traj : Fin t → Ω, trajWeight μ traj * φ traj

@[simp]
public theorem trajExpect_zero {Ω : Type*} [Fintype Ω] (μ : PMF Ω)
    (φ : (Fin 0 → Ω) → ℝ) : trajExpect μ φ = φ Fin.elim0 := by
  unfold trajExpect trajWeight
  rw [Fintype.sum_unique]
  simp [Subsingleton.elim (default : Fin 0 → Ω) Fin.elim0]

public theorem trajWeight_snoc {Ω : Type*} (μ : PMF Ω) {t : ℕ}
    (pref : Fin t → Ω) (s : Ω) :
    trajWeight μ (Fin.snoc pref s) = trajWeight μ pref * (μ s).toReal := by
  unfold trajWeight
  rw [Fin.prod_univ_castSucc]
  simp

/-- Tower property for i.i.d. finite trajectories: expectation over `Fin (t + 1) → Ω`
factors as outer expectation over `Fin t → Ω` of the inner one-step `pmfExpect`. -/
public theorem trajExpect_succ {Ω : Type*} [Fintype Ω] (μ : PMF Ω) {t : ℕ}
    (φ : (Fin (t + 1) → Ω) → ℝ) :
    trajExpect μ φ =
      trajExpect μ (fun pref ↦ pmfExpect μ (fun s ↦ φ (Fin.snoc (α := fun _ ↦ Ω) pref s))) := by
  unfold trajExpect pmfExpect
  have hbij :
      (∑ traj : Fin (t + 1) → Ω, trajWeight μ traj * φ traj) =
        ∑ p : (Fin t → Ω) × Ω,
          trajWeight μ (Fin.snoc (α := fun _ ↦ Ω) p.1 p.2) *
            φ (Fin.snoc (α := fun _ ↦ Ω) p.1 p.2) := by
    let e : (Fin t → Ω) × Ω ≃ (Fin (t + 1) → Ω) :=
      { toFun := fun p ↦ Fin.snoc (α := fun _ ↦ Ω) p.1 p.2
        invFun := fun traj ↦ (Fin.init traj, traj (Fin.last t))
        left_inv := fun p ↦ Prod.ext (by simp) (by simp)
        right_inv := fun traj ↦ Fin.snoc_init_self traj }
    exact (Equiv.sum_comp e (fun traj ↦ trajWeight μ traj * φ traj)).symm
  rw [hbij, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun pref _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [trajWeight_snoc, mul_assoc]

public theorem trajExpect_add {Ω : Type*} [Fintype Ω] (μ : PMF Ω) {t : ℕ}
    (φ ψ : (Fin t → Ω) → ℝ) :
    trajExpect μ (fun traj ↦ φ traj + ψ traj) = trajExpect μ φ + trajExpect μ ψ := by
  unfold trajExpect
  simp only [mul_add, Finset.sum_add_distrib]

public theorem trajExpect_sub {Ω : Type*} [Fintype Ω] (μ : PMF Ω) {t : ℕ}
    (φ ψ : (Fin t → Ω) → ℝ) :
    trajExpect μ (fun traj ↦ φ traj - ψ traj) = trajExpect μ φ - trajExpect μ ψ := by
  unfold trajExpect
  simp only [mul_sub, Finset.sum_sub_distrib]

public theorem trajExpect_const_mul {Ω : Type*} [Fintype Ω] (μ : PMF Ω) {t : ℕ} (c : ℝ)
    (φ : (Fin t → Ω) → ℝ) :
    trajExpect μ (fun traj ↦ c * φ traj) = c * trajExpect μ φ := by
  unfold trajExpect
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun traj _ ↦ ?_
  ring

public theorem trajExpect_mono {Ω : Type*} [Fintype Ω] (μ : PMF Ω) {t : ℕ}
    {φ ψ : (Fin t → Ω) → ℝ} (h : ∀ traj, φ traj ≤ ψ traj) :
    trajExpect μ φ ≤ trajExpect μ ψ := by
  unfold trajExpect
  refine Finset.sum_le_sum fun traj _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (h traj) (trajWeight_nonneg μ traj)

public theorem trajExpect_sum {Ω ι : Type*} [Fintype Ω] (μ : PMF Ω) {t : ℕ}
    (s : Finset ι) (φ : ι → (Fin t → Ω) → ℝ) :
    trajExpect μ (fun traj ↦ ∑ i ∈ s, φ i traj) = ∑ i ∈ s, trajExpect μ (φ i) := by
  unfold trajExpect
  simp only [Finset.mul_sum]
  exact Finset.sum_comm

/-- Expectation of a prefix-adapted function of length `t` embedded into a longer trajectory
of length `T ≥ t` equals its expectation over `Fin t → Ω`. -/
public theorem trajExpect_prefix {Ω : Type*} [Fintype Ω] (μ : PMF Ω) {t T : ℕ} (ht : t ≤ T)
    (φ : (Fin t → Ω) → ℝ) :
    trajExpect μ (fun traj : Fin T → Ω ↦ φ (fun i : Fin t ↦ traj (Fin.castLE ht i))) =
      trajExpect μ φ := by
  induction T with
  | zero =>
    have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht
    subst ht0
    simp
  | succ k ih =>
    rcases Nat.lt_or_eq_of_le ht with hlt | rfl
    · have hle : t ≤ k := Nat.lt_succ_iff.mp hlt
      rw [trajExpect_succ]
      have hconst : ∀ pref : Fin k → Ω,
          pmfExpect μ (fun s ↦
            φ (fun i : Fin t ↦ Fin.snoc (α := fun _ ↦ Ω) pref s (Fin.castLE ht i))) =
            φ (fun i : Fin t ↦ pref (Fin.castLE hle i)) := fun pref ↦ by
        have hsnoc : ∀ s : Ω,
            (fun i : Fin t ↦ Fin.snoc (α := fun _ ↦ Ω) pref s (Fin.castLE ht i)) =
              (fun i : Fin t ↦ pref (Fin.castLE hle i)) := fun s ↦ by
          funext i
          have hcast : Fin.castLE ht i = Fin.castSucc (Fin.castLE hle i) := by
            ext; rfl
          rw [hcast, Fin.snoc_castSucc]
        simp_rw [hsnoc]
        exact pmfExpect_const μ _
      simp_rw [hconst]
      exact ih hle
    · simp

/-- General causal stochastic iterate driven by a step function `next k pref w s`. -/
public noncomputable def qnIterate {Ω : Type*} {d : ℕ}
    (w0 : EuclideanSpace ℝ (Fin d))
    (next : (k : ℕ) → (Fin k → Ω) → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d)) :
    (t : ℕ) → (Fin t → Ω) → EuclideanSpace ℝ (Fin d)
  | 0, _ => w0
  | t + 1, traj =>
    let pref := Fin.init traj
    next t pref (qnIterate w0 next t pref) (traj (Fin.last t))

@[simp]
public theorem qnIterate_zero {Ω : Type*} {d : ℕ}
    (w0 : EuclideanSpace ℝ (Fin d))
    (next : (k : ℕ) → (Fin k → Ω) → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (traj : Fin 0 → Ω) :
    qnIterate w0 next 0 traj = w0 := by
  unfold qnIterate
  rfl

@[simp]
public theorem qnIterate_snoc {Ω : Type*} {d : ℕ}
    (w0 : EuclideanSpace ℝ (Fin d))
    (next : (k : ℕ) → (Fin k → Ω) → EuclideanSpace ℝ (Fin d) → Ω → EuclideanSpace ℝ (Fin d))
    (t : ℕ) (pref : Fin t → Ω) (s : Ω) :
    qnIterate w0 next (t + 1) (Fin.snoc (α := fun _ ↦ Ω) pref s) =
      next t pref (qnIterate w0 next t pref) s := by
  simp [qnIterate, Fin.init_snoc, Fin.snoc_last]

/-- Stochastic quasi-Newton / FIM-based L-BFGS iterate
`ω_{t+1} = ω_t - α 𝐇_t ∇ f^{S_t}(ω_t)` (`main.tex:330-331, 824`). -/
public noncomputable def fimLBFGSIterate {Ω : Type*} {d : ℕ}
    (w0 : EuclideanSpace ℝ (Fin d))
    (H : (k : ℕ) → (Fin k → Ω) → Matrix (Fin d) (Fin d) ℝ)
    (gradOracle : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℝ) : (t : ℕ) → (Fin t → Ω) → EuclideanSpace ℝ (Fin d) :=
  qnIterate w0 (fun k pref w s ↦ w - α • Matrix.toEuclideanLin (H k pref) (gradOracle s w))

@[simp]
public theorem fimLBFGSIterate_zero {Ω : Type*} {d : ℕ}
    (w0 : EuclideanSpace ℝ (Fin d))
    (H : (k : ℕ) → (Fin k → Ω) → Matrix (Fin d) (Fin d) ℝ)
    (gradOracle : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (traj : Fin 0 → Ω) :
    fimLBFGSIterate w0 H gradOracle α 0 traj = w0 := by
  unfold fimLBFGSIterate
  exact qnIterate_zero w0 _ traj

@[simp]
public theorem fimLBFGSIterate_snoc {Ω : Type*} {d : ℕ}
    (w0 : EuclideanSpace ℝ (Fin d))
    (H : (k : ℕ) → (Fin k → Ω) → Matrix (Fin d) (Fin d) ℝ)
    (gradOracle : Ω → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (t : ℕ) (pref : Fin t → Ω) (s : Ω) :
    fimLBFGSIterate w0 H gradOracle α (t + 1) (Fin.snoc (α := fun _ ↦ Ω) pref s) =
      fimLBFGSIterate w0 H gradOracle α t pref -
        α • Matrix.toEuclideanLin (H t pref)
          (gradOracle s (fimLBFGSIterate w0 H gradOracle α t pref)) := by
  simp [fimLBFGSIterate]

/-- Valid communication parameter triples `(d, τ, m)` satisfying Algorithm 1's `m ≥ 1`
(`main.tex:321`) and Theorem 3's `τ ≥ m² + m` (`main.tex:541`). -/
@[ext]
public structure ValidCommParams where
  /-- Model parameter dimension `d`. -/
  d : ℕ
  /-- Number of edge clients `τ`. -/
  τ : ℕ
  /-- L-BFGS memory size `m`. -/
  m : ℕ
  /-- Algorithm 1 requires positive memory size `m ≥ 1`. -/
  hm : 1 ≤ m
  /-- Theorem 3 regime `τ ≥ m² + m`. -/
  hτ : m ^ 2 + m ≤ τ

end Papers.arxiv_2110_07567
