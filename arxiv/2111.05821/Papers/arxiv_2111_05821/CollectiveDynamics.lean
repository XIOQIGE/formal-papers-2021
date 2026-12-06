module

public import PaperLib.Analysis.ODE.BlockCompanion4
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Papers.arxiv_2111_05821.FormationGeometry

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Collective State-Space Dynamics, Cooperative Observability, and Error Dynamics

Formalization of Section 3 (`Collective Dynamics of MQS`) of Hamid Emadi, Harshvardhan Uppaluru,
Hashem Ashrafiuon, and Hossein Rastgoftar, *Collision-Free Continuum Deformation Coordination of
a Multi-Quadcopter System Using Cooperative Localization* (`arXiv:2111.05821`, 2021-11-10):

1. **Weight, Laplacian, and leader-input matrices**: `barycentricWeightSubmatrix` (`W₀`),
   nilpotent `weightMatrix` (`W`, `W * W = 0`), invertible lower-triangular `collectiveLaplacian`
   (`L = W - I`, determinant `(-1)^(3+m)`, inverse `-(1 + W)`), `leaderInputMatrix` (`L₀`), and
   `followerExtensionMatrix` (`H = -L⁻¹ L₀ = [I₃; W₀]`).
2. **Vectorization and desired concatenation**: `desiredConcatVec` (`(I₃ ⊗ₖ H) *ᵥ sL`),
   `leaderDesiredStack`, and `desiredConcatVec_leaderDesiredStack` via
   `Matrix.kronecker_mulVec_vec`.
3. **Collective state-space matrices and Hurwitz stability**: `collectiveSysA` (`A_SYS` via
   `Matrix.blockCompanion4`), `collectiveSysB` (`B_SYS`), `charpoly_collectiveSysA`, and
   `isHurwitzStable_collectiveSysA_iff`.
4. **Measurement matrices and cooperative observability**: `MeasRowIdx`, `measMatrixC₀`,
   `measMatrixC` (`I₁₂ ⊗ₖ C₀`), and reachability-to-injectivity theorems
   (`measMatrixC₀_mulVec_injective`, `measMatrixC_mulVec_injective`) under
   `IsLeaderReachableByNbr`.
5. **Tracking error dynamics**: `blockDiag4H`, `shiftJet4`, `errorForcingVec`, and the exact
   repaired error ODE `hasDerivAt_collectiveError`.
6. **Non-vacuity witness**: instantiation on `witnessLeaders`, `witnessFollowers`, `witnessNbr`,
   and `K = (10, 35, 50, 35)`.

## Main declarations

- `Papers.arxiv_2111_05821.barycentricWeightSubmatrix`, `Papers.arxiv_2111_05821.weightMatrix`,
  `Papers.arxiv_2111_05821.weightMatrix_sq_eq_zero`,
  `Papers.arxiv_2111_05821.collectiveLaplacian`,
  `Papers.arxiv_2111_05821.collectiveLaplacian_eq_fromBlocks`,
  `Papers.arxiv_2111_05821.det_collectiveLaplacian`,
  `Papers.arxiv_2111_05821.isUnit_collectiveLaplacian`,
  `Papers.arxiv_2111_05821.inv_collectiveLaplacian`,
  `Papers.arxiv_2111_05821.leaderInputMatrix`,
  `Papers.arxiv_2111_05821.followerExtensionMatrix`,
  `Papers.arxiv_2111_05821.followerExtensionMatrix_eq_stack`,
  `Papers.arxiv_2111_05821.collectiveLaplacian_mul_followerExtensionMatrix`
- `Papers.arxiv_2111_05821.desiredConcatVec`, `Papers.arxiv_2111_05821.leaderDesiredStack`,
  `Papers.arxiv_2111_05821.desiredConcatVec_leaderDesiredStack`
- `Papers.arxiv_2111_05821.collectiveSysA`, `Papers.arxiv_2111_05821.collectiveSysB`,
  `Papers.arxiv_2111_05821.erratum_collectiveSysB_dim_mismatch`,
  `Papers.arxiv_2111_05821.charpoly_collectiveSysA`,
  `Papers.arxiv_2111_05821.isHurwitzStable_collectiveSysA_iff`
- `Papers.arxiv_2111_05821.MeasRowIdx`, `Papers.arxiv_2111_05821.measMatrixC₀`,
  `Papers.arxiv_2111_05821.measMatrixC`,
  `Papers.arxiv_2111_05821.IsLeaderReachableByNbr`,
  `Papers.arxiv_2111_05821.measMatrixC₀_mulVec_injective`,
  `Papers.arxiv_2111_05821.measMatrixC_mulVec_injective`,
  `Papers.arxiv_2111_05821.paperLiteralC₀`,
  `Papers.arxiv_2111_05821.erratum_literalC₀_rows_zero`
- `Papers.arxiv_2111_05821.blockDiag4H`, `Papers.arxiv_2111_05821.shiftJet4`,
  `Papers.arxiv_2111_05821.errorForcingVec`,
  `Papers.arxiv_2111_05821.hasDerivAt_collectiveError`,
  `Papers.arxiv_2111_05821.erratum_errorVec_dim_mismatch`,
  `Papers.arxiv_2111_05821.erratum_errorDynamics_HT_dim_and_sign`
- `Papers.arxiv_2111_05821.witnessW₀`,
  `Papers.arxiv_2111_05821.isLeaderReachableByNbr_witnessNbr`,
  `Papers.arxiv_2111_05821.witness_collective_dynamics`

## Source correspondence

- `mainECC.tex`, Section 3
  (Collective Dynamics of MQS, lines 212–350): `barycentricWeightSubmatrix`,
  `weightMatrix`, `collectiveLaplacian`, `collectiveSysA` and `collectiveSysB`
  (network state space, lines 256–292), `measMatrixC`
  (network state-space output, lines 275–296), `leaderInputMatrix` (lines 298–303),
  `leaderDesiredStack` (lines 305–309), `measMatrixC₀` (lines 311–319), `desiredConcatVec` and
  `followerExtensionMatrix` (lines 321–327), and `hasDerivAt_collectiveError`
  (network error dynamics, lines 329–349).

## Formalization Notes

- **Erratum 1 (`erratum_collectiveSysB_dim_mismatch`, `mainECC.tex:279`)**: `mainECC.tex` states
  `B_SYS ∈ ℝ^{12N × 12N}`, whereas `S_L ∈ ℝ^9` and `(S_L, Ṡ_L, S̈_L, S⃛_L)` has dimension `36`;
  `collectiveSysB` is `12N × 36`, so `12(3 + m) ≠ 36` for every `m ≥ 1` (`N ≥ 4`).
- **Erratum 2 (`erratum_errorVec_dim_mismatch`, `erratum_errorDynamics_HT_dim_and_sign`,
  `mainECC.tex:329, 347`)**: line 329 writes `E(t) = Y(t) - Y_d(t)` where `Y(t) ∈ ℝ^{36(N-2)}`
  and `Y_d(t) ∈ ℝ^{3N}` (`36(N - 2) ≠ 3N` for all `N ≥ 1`; `X(t) - Y_d(t)` is meant). Line 347
  writes `+ (I₃ ⊗ Hᵀ) S₄` instead of `- (I₃ ⊗ H) S₄`: `I₃ ⊗ Hᵀ` has `9` rows rather than
  `3(3 + m)` when `m ≥ 1`, and for `m = 0` (`N = 3`) the sign is opposite.
- **Erratum 4 (`erratum_literalC₀_rows_zero`, `mainECC.tex:311–319`)**: the literal entry rule for
  `C₀ ∈ ℝ^{3(N-2) × N}` compares row index `i` directly against vertex indices `j ∈ {1..N}` and
  reverses `(j, i) ∈ E, j ∈ V_F`, leaving every row `r` with `N ≤ r` identically zero for `m ≥ 1`.
-/

public section

open scoped Kronecker Matrix

namespace Papers.arxiv_2111_05821

private lemma fin4_forall {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ r : Fin 4, P r := by
  intro r
  fin_cases r
  · exact h0
  · exact h1
  · exact h2
  · exact h3

section WeightAndLaplacian

/-- Follower barycentric weight matrix `W₀ : Matrix (Fin m) (Fin 3) ℝ`, whose `(i, j)`-entry is
the `j`-th barycentric weight of follower `i` relative to leader reference positions `rL₀`. -/
noncomputable def barycentricWeightSubmatrix {m : ℕ}
    (rL₀ : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (rF₀ : Fin m → EuclideanSpace ℝ (Fin 2)) : Matrix (Fin m) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ barycentricWeights rL₀ (rF₀ i) j

lemma barycentricWeightSubmatrix_def {m : ℕ} (rL₀ : Fin 3 → EuclideanSpace ℝ (Fin 2))
    (rF₀ : Fin m → EuclideanSpace ℝ (Fin 2)) :
    barycentricWeightSubmatrix rL₀ rF₀ =
      Matrix.of fun i j ↦ barycentricWeights rL₀ (rF₀ i) j := by rfl

@[simp, grind =] theorem barycentricWeightSubmatrix_apply {m : ℕ}
    (rL₀ : Fin 3 → EuclideanSpace ℝ (Fin 2)) (rF₀ : Fin m → EuclideanSpace ℝ (Fin 2))
    (i : Fin m) (j : Fin 3) :
    barycentricWeightSubmatrix rL₀ rF₀ i j = barycentricWeights rL₀ (rF₀ i) j := by rfl

/-- When `rL₀` is affinely independent, each row of `barycentricWeightSubmatrix rL₀ rF₀` sums
to `1`. -/
theorem sum_barycentricWeightSubmatrix_row {m : ℕ} {rL₀ : Fin 3 → EuclideanSpace ℝ (Fin 2)}
    (hInd : AffineIndependent ℝ rL₀) (rF₀ : Fin m → EuclideanSpace ℝ (Fin 2)) (i : Fin m) :
    ∑ j : Fin 3, barycentricWeightSubmatrix rL₀ rF₀ i j = 1 :=
  sum_barycentricWeights_eq_one hInd (rF₀ i)

/-- Collective coupling weight matrix `W` on `AgentIdx m = Fin 3 ⊕ Fin m`, having lower-left
follower-leader block `W₀` and zero blocks elsewhere. -/
def weightMatrix {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ) : Matrix (AgentIdx m) (AgentIdx m) ℝ :=
  Matrix.fromBlocks 0 0 W₀ 0

lemma weightMatrix_def {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ) :
    weightMatrix W₀ = Matrix.fromBlocks 0 0 W₀ 0 := by rfl

@[simp, grind =] theorem weightMatrix_apply_inl_inl {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ)
    (j k : Fin 3) : weightMatrix W₀ (Sum.inl j) (Sum.inl k) = 0 := by rfl
@[simp, grind =] theorem weightMatrix_apply_inl_inr {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ)
    (j : Fin 3) (i : Fin m) : weightMatrix W₀ (Sum.inl j) (Sum.inr i) = 0 := by rfl
@[simp, grind =] theorem weightMatrix_apply_inr_inl {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ)
    (i : Fin m) (j : Fin 3) : weightMatrix W₀ (Sum.inr i) (Sum.inl j) = W₀ i j := by rfl
@[simp, grind =] theorem weightMatrix_apply_inr_inr {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ)
    (i k : Fin m) : weightMatrix W₀ (Sum.inr i) (Sum.inr k) = 0 := by rfl

/-- The collective weight matrix `weightMatrix W₀` is nilpotent of index `2`. -/
theorem weightMatrix_sq_eq_zero {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ) :
    weightMatrix W₀ * weightMatrix W₀ = 0 := by
  rw [weightMatrix_def, Matrix.fromBlocks_multiply]; simp

/-- Collective graph Laplacian `L = W - I` on `AgentIdx m`. -/
def collectiveLaplacian {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ) :
    Matrix (AgentIdx m) (AgentIdx m) ℝ := weightMatrix W₀ - 1

lemma collectiveLaplacian_def {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ) :
    collectiveLaplacian W₀ = weightMatrix W₀ - 1 := by rfl

/-- Block-matrix form `Matrix.fromBlocks (-1) 0 W₀ (-1)` of `collectiveLaplacian W₀`. -/
theorem collectiveLaplacian_eq_fromBlocks {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ) :
    collectiveLaplacian W₀ = Matrix.fromBlocks (-1) 0 W₀ (-1) := by
  ext (i | i) (j | j) <;> simp [collectiveLaplacian_def, Matrix.one_apply]

@[simp, grind =] theorem collectiveLaplacian_apply_inl_inl {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ)
    (j k : Fin 3) : collectiveLaplacian W₀ (Sum.inl j) (Sum.inl k) = if j = k then -1 else 0 := by
  by_cases h : j = k <;> simp [collectiveLaplacian_def, h]
@[simp, grind =] theorem collectiveLaplacian_apply_inl_inr {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ)
    (j : Fin 3) (i : Fin m) : collectiveLaplacian W₀ (Sum.inl j) (Sum.inr i) = 0 := by
  simp [collectiveLaplacian_def]
@[simp, grind =] theorem collectiveLaplacian_apply_inr_inl {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ)
    (i : Fin m) (j : Fin 3) : collectiveLaplacian W₀ (Sum.inr i) (Sum.inl j) = W₀ i j := by
  simp [collectiveLaplacian_def]
@[simp, grind =] theorem collectiveLaplacian_apply_inr_inr {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ)
    (i k : Fin m) : collectiveLaplacian W₀ (Sum.inr i) (Sum.inr k) = if i = k then -1 else 0 := by
  by_cases h : i = k <;> simp [collectiveLaplacian_def, h]

/-- Determinant of `collectiveLaplacian W₀` equals `(-1 : ℝ) ^ (3 + m)`. -/
theorem det_collectiveLaplacian {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ) :
    (collectiveLaplacian W₀).det = (-1 : ℝ) ^ (3 + m) := by
  rw [collectiveLaplacian_eq_fromBlocks, Matrix.det_fromBlocks_zero₁₂]
  simp [Matrix.det_neg, pow_add]

/-- For every `W₀`, `collectiveLaplacian W₀` is a unit in `Matrix (AgentIdx m) (AgentIdx m) ℝ`. -/
theorem isUnit_collectiveLaplacian {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ) :
    IsUnit (collectiveLaplacian W₀) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_collectiveLaplacian]
  exact IsUnit.pow (3 + m) isUnit_one.neg

/-- Exact inverse `-(1 + weightMatrix W₀)` of `collectiveLaplacian W₀`. -/
theorem inv_collectiveLaplacian {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ) :
    (collectiveLaplacian W₀)⁻¹ = -(1 + weightMatrix W₀) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [collectiveLaplacian_def]
  calc
    (weightMatrix W₀ - 1) * -(1 + weightMatrix W₀)
        = -(weightMatrix W₀ * weightMatrix W₀ - 1) := by noncomm_ring
    _ = 1 := by simp [weightMatrix_sq_eq_zero]

/-- Block-matrix inverse `Matrix.fromBlocks (-1) 0 (-W₀) (-1)` of `collectiveLaplacian W₀`. -/
theorem inv_collectiveLaplacian_eq_fromBlocks {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ) :
    (collectiveLaplacian W₀)⁻¹ = Matrix.fromBlocks (-1) 0 (-W₀) (-1) := by
  rw [inv_collectiveLaplacian]
  ext (i | i) (j | j) <;> simp [Matrix.one_apply]

/-- Right inverse identity `L * L⁻¹ = 1` for `collectiveLaplacian W₀`. -/
theorem collectiveLaplacian_mul_inv {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ) :
    collectiveLaplacian W₀ * (collectiveLaplacian W₀)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _
    ((Matrix.isUnit_iff_isUnit_det (collectiveLaplacian W₀)).mp (isUnit_collectiveLaplacian W₀))

/-- Left inverse identity `L⁻¹ * L = 1` for `collectiveLaplacian W₀`. -/
theorem inv_mul_collectiveLaplacian {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ) :
    (collectiveLaplacian W₀)⁻¹ * collectiveLaplacian W₀ = 1 :=
  Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det (collectiveLaplacian W₀)).mp (isUnit_collectiveLaplacian W₀))

/-- Leader injection matrix `L₀ = [I₃; 0]` mapping `Fin 3` into `AgentIdx m`. -/
def leaderInputMatrix (m : ℕ) : Matrix (AgentIdx m) (Fin 3) ℝ :=
  Matrix.of fun a j ↦ match a with | Sum.inl j' => if j' = j then 1 else 0 | Sum.inr _ => 0

lemma leaderInputMatrix_def (m : ℕ) :
    leaderInputMatrix m = Matrix.of fun a j ↦
      match a with | Sum.inl j' => if j' = j then 1 else 0 | Sum.inr _ => 0 := by rfl

@[simp, grind =] theorem leaderInputMatrix_apply_inl (m : ℕ) (j' j : Fin 3) :
    leaderInputMatrix m (Sum.inl j') j = if j' = j then 1 else 0 := by rfl

@[simp, grind =] theorem leaderInputMatrix_apply_inr (m : ℕ) (i : Fin m) (j : Fin 3) :
    leaderInputMatrix m (Sum.inr i) j = 0 := by rfl

/-- Follower extension matrix `H = -L⁻¹ * L₀` mapping leader desired coordinates to all agents. -/
noncomputable def followerExtensionMatrix {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ) :
    Matrix (AgentIdx m) (Fin 3) ℝ :=
  -(collectiveLaplacian W₀)⁻¹ * leaderInputMatrix m

lemma followerExtensionMatrix_def {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ) :
    followerExtensionMatrix W₀ = -(collectiveLaplacian W₀)⁻¹ * leaderInputMatrix m := by rfl

/-- Explicit stacked block form `[I₃; W₀]` of `followerExtensionMatrix W₀`. -/
theorem followerExtensionMatrix_eq_stack {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ) :
    followerExtensionMatrix W₀ = Matrix.of fun a j ↦
      match a with | Sum.inl j' => if j' = j then 1 else 0 | Sum.inr i => W₀ i j := by
  rw [followerExtensionMatrix_def, inv_collectiveLaplacian, neg_neg]
  ext a j
  rcases a with j' | i <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply, eq_comm]

@[simp, grind =] theorem followerExtensionMatrix_apply_inl {m : ℕ}
    (W₀ : Matrix (Fin m) (Fin 3) ℝ) (j' j : Fin 3) :
    followerExtensionMatrix W₀ (Sum.inl j') j = if j' = j then 1 else 0 := by
  rw [followerExtensionMatrix_eq_stack]; rfl

@[simp, grind =] theorem followerExtensionMatrix_apply_inr {m : ℕ}
    (W₀ : Matrix (Fin m) (Fin 3) ℝ) (i : Fin m) (j : Fin 3) :
    followerExtensionMatrix W₀ (Sum.inr i) j = W₀ i j := by
  rw [followerExtensionMatrix_eq_stack]; rfl

/-- Fundamental algebraic identity `L * H = -L₀`. -/
theorem collectiveLaplacian_mul_followerExtensionMatrix {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ) :
    collectiveLaplacian W₀ * followerExtensionMatrix W₀ = -leaderInputMatrix m := by
  rw [followerExtensionMatrix_def, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc,
    collectiveLaplacian_mul_inv, Matrix.one_mul]

end WeightAndLaplacian

section DesiredVectorization

/-- Concatenated desired position vector `(I₃ ⊗ₖ H) *ᵥ sL` indexed by `Fin 3 × AgentIdx m`. -/
noncomputable def desiredConcatVec {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ)
    (sL : Fin 3 × Fin 3 → ℝ) : Fin 3 × AgentIdx m → ℝ :=
  ((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ followerExtensionMatrix W₀) *ᵥ sL

lemma desiredConcatVec_def {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ) (sL : Fin 3 × Fin 3 → ℝ) :
    desiredConcatVec W₀ sL =
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ followerExtensionMatrix W₀) *ᵥ sL := by rfl

/-- Column-stacked vectorization of the `3 × 3` matrix of leader desired coordinates at time `t`,
ordered by `(c, j) ↦ rLd j t c`. -/
def leaderDesiredStack (rLd : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    Fin 3 × Fin 3 → ℝ :=
  Matrix.vec (Matrix.of fun j c ↦ rLd j t c)

lemma leaderDesiredStack_def (rLd : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    leaderDesiredStack rLd t = Matrix.vec (Matrix.of fun j c ↦ rLd j t c) := by rfl

@[simp, grind =] theorem leaderDesiredStack_apply
    (rLd : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) (c j : Fin 3) :
    leaderDesiredStack rLd t (c, j) = rLd j t c := by rfl

/-- Acting by `(I₃ ⊗ₖ H)` on `leaderDesiredStack rLd t` yields the leader desired coordinates on
`Sum.inl` and `followerDesiredPos` on `Sum.inr`. -/
theorem desiredConcatVec_leaderDesiredStack {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ)
    (rLd : Fin 3 → ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    (∀ (c : Fin 3) (j : Fin 3),
      desiredConcatVec W₀ (leaderDesiredStack rLd t) (c, Sum.inl j) = rLd j t c) ∧
    (∀ (c : Fin 3) (i : Fin m),
      desiredConcatVec W₀ (leaderDesiredStack rLd t) (c, Sum.inr i) =
        followerDesiredPos (fun a b ↦ W₀ a b) rLd i t c) := by
  have hvec :
      desiredConcatVec W₀ (leaderDesiredStack rLd t) =
        Matrix.vec (followerExtensionMatrix W₀ * Matrix.of fun j c ↦ rLd j t c) := by
    rw [desiredConcatVec_def, leaderDesiredStack_def, Matrix.kronecker_mulVec_vec,
      Matrix.transpose_one, Matrix.mul_one]
  refine ⟨fun c j ↦ ?_, fun c i ↦ ?_⟩
  · rw [hvec, Matrix.vec, Matrix.mul_apply]; simp
  · rw [hvec, Matrix.vec, Matrix.mul_apply, followerDesiredPos_def]
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

end DesiredVectorization

section CollectiveStateSpace

/-- Collective state matrix `A_SYS` defined as the fourth-order block companion matrix of
`I₃ ⊗ₖ collectiveLaplacian W₀` with feedback gains `K₁, K₂, K₃, K₄`. -/
def collectiveSysA {m : ℕ} (K₁ K₂ K₃ K₄ : ℝ) (W₀ : Matrix (Fin m) (Fin 3) ℝ) :
    Matrix (Fin 4 × (Fin 3 × AgentIdx m)) (Fin 4 × (Fin 3 × AgentIdx m)) ℝ :=
  Matrix.blockCompanion4 K₁ K₂ K₃ K₄ ((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ collectiveLaplacian W₀)

lemma collectiveSysA_def {m : ℕ} (K₁ K₂ K₃ K₄ : ℝ) (W₀ : Matrix (Fin m) (Fin 3) ℝ) :
    collectiveSysA K₁ K₂ K₃ K₄ W₀ =
      Matrix.blockCompanion4 K₁ K₂ K₃ K₄
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ collectiveLaplacian W₀) := by rfl

/-- Blockwise action of `collectiveSysA K₁ K₂ K₃ K₄ W₀` on a state vector. -/
theorem collectiveSysA_mulVec {m : ℕ} (K₁ K₂ K₃ K₄ : ℝ) (W₀ : Matrix (Fin m) (Fin 3) ℝ)
    (v : Fin 4 × (Fin 3 × AgentIdx m) → ℝ) :
    collectiveSysA K₁ K₂ K₃ K₄ W₀ *ᵥ v = fun (r, i) ↦
      let M := (1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ collectiveLaplacian W₀
      match r with
      | 0 => v (1, i)
      | 1 => v (2, i)
      | 2 => v (3, i)
      | 3 => (K₄ • (M *ᵥ fun j ↦ v (0, j)) + K₃ • (M *ᵥ fun j ↦ v (1, j)) +
          K₂ • (M *ᵥ fun j ↦ v (2, j)) + K₁ • (M *ᵥ fun j ↦ v (3, j))) i := by
  rw [collectiveSysA_def, Matrix.blockCompanion4_mulVec]
  ext ⟨r, i⟩
  revert r
  exact fin4_forall rfl rfl rfl rfl

/-- Collective input matrix `B_SYS` of dimension `(12 * (3 + m)) × 36`, with zero block rows
`0, 1, 2` and block row `3` equal to
`[K₄ (I₃ ⊗ₖ L₀), K₃ (I₃ ⊗ₖ L₀), K₂ (I₃ ⊗ₖ L₀), K₁ (I₃ ⊗ₖ L₀)]`. -/
def collectiveSysB (K₁ K₂ K₃ K₄ : ℝ) (m : ℕ) :
    Matrix (Fin 4 × (Fin 3 × AgentIdx m)) (Fin 4 × (Fin 3 × Fin 3)) ℝ :=
  Matrix.of fun (r, i) (c, j) ↦
    match r with
    | 3 => (if c = 0 then K₄ else if c = 1 then K₃ else if c = 2 then K₂ else K₁) *
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ leaderInputMatrix m) i j
    | _ => 0

lemma collectiveSysB_def (K₁ K₂ K₃ K₄ : ℝ) (m : ℕ) :
    collectiveSysB K₁ K₂ K₃ K₄ m = Matrix.of fun (r, i) (c, j) ↦
      match r with
      | 3 => (if c = 0 then K₄ else if c = 1 then K₃ else if c = 2 then K₂ else K₁) *
          ((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ leaderInputMatrix m) i j
      | _ => 0 := by rfl

@[simp, grind =] theorem collectiveSysB_apply_zero (K₁ K₂ K₃ K₄ : ℝ) (m : ℕ)
    (i : Fin 3 × AgentIdx m) (c : Fin 4) (j : Fin 3 × Fin 3) :
    collectiveSysB K₁ K₂ K₃ K₄ m (0, i) (c, j) = 0 := by rfl
@[simp, grind =] theorem collectiveSysB_apply_one (K₁ K₂ K₃ K₄ : ℝ) (m : ℕ)
    (i : Fin 3 × AgentIdx m) (c : Fin 4) (j : Fin 3 × Fin 3) :
    collectiveSysB K₁ K₂ K₃ K₄ m (1, i) (c, j) = 0 := by rfl
@[simp, grind =] theorem collectiveSysB_apply_two (K₁ K₂ K₃ K₄ : ℝ) (m : ℕ)
    (i : Fin 3 × AgentIdx m) (c : Fin 4) (j : Fin 3 × Fin 3) :
    collectiveSysB K₁ K₂ K₃ K₄ m (2, i) (c, j) = 0 := by rfl
@[simp, grind =] theorem collectiveSysB_apply_three (K₁ K₂ K₃ K₄ : ℝ) (m : ℕ)
    (i : Fin 3 × AgentIdx m) (c : Fin 4) (j : Fin 3 × Fin 3) :
    collectiveSysB K₁ K₂ K₃ K₄ m (3, i) (c, j) =
      (if c = 0 then K₄ else if c = 1 then K₃ else if c = 2 then K₂ else K₁) *
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ leaderInputMatrix m) i j := by rfl

/-- Blockwise action of `collectiveSysB K₁ K₂ K₃ K₄ m` on a leader-jet vector. -/
theorem collectiveSysB_mulVec (K₁ K₂ K₃ K₄ : ℝ) (m : ℕ) (v : Fin 4 × (Fin 3 × Fin 3) → ℝ) :
    collectiveSysB K₁ K₂ K₃ K₄ m *ᵥ v = fun (r, i) ↦
      let M := (1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ leaderInputMatrix m
      match r with
      | 3 => (K₄ • (M *ᵥ fun j ↦ v (0, j)) + K₃ • (M *ᵥ fun j ↦ v (1, j)) +
          K₂ • (M *ᵥ fun j ↦ v (2, j)) + K₁ • (M *ᵥ fun j ↦ v (3, j))) i
      | _ => 0 := by
  ext ⟨r, i⟩; revert r
  refine fin4_forall ?_ ?_ ?_ ?_ <;>
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_four,
      Finset.mul_sum, mul_assoc, add_assoc]

/-- Statement discrepancy in the column dimension of `B_SYS`: `collectiveSysB` has `12 * (3 + m)`
rows and `36` columns, which never coincide when `m ≥ 1` (`N ≥ 4`). -/
theorem erratum_collectiveSysB_dim_mismatch (m : ℕ) (hm : 1 ≤ m) :
    Fintype.card (Fin 4 × (Fin 3 × AgentIdx m)) = 12 * (3 + m) ∧
      Fintype.card (Fin 4 × (Fin 3 × Fin 3)) = 36 ∧ 12 * (3 + m) ≠ 36 := by
  have hrow : Fintype.card (Fin 4 × (Fin 3 × AgentIdx m)) = 12 * (3 + m) := by
    simp [Fintype.card_sum]; omega
  exact ⟨hrow, by simp, by omega⟩

/-- Exact characteristic polynomial of `collectiveSysA`:
`(X⁴ + K₁ X³ + K₂ X² + K₃ X + K₄) ^ (3 * (3 + m))`. -/
theorem charpoly_collectiveSysA {m : ℕ} (K₁ K₂ K₃ K₄ : ℝ) (W₀ : Matrix (Fin m) (Fin 3) ℝ) :
    (collectiveSysA K₁ K₂ K₃ K₄ W₀).charpoly =
      (Polynomial.X ^ 4 + Polynomial.C K₁ * Polynomial.X ^ 3 +
        Polynomial.C K₂ * Polynomial.X ^ 2 + Polynomial.C K₃ * Polynomial.X +
        Polynomial.C K₄) ^ (3 * (3 + m)) := by
  let q : Polynomial ℝ :=
    Polynomial.C K₁ * Polynomial.X ^ 3 + Polynomial.C K₂ * Polynomial.X ^ 2 +
      Polynomial.C K₃ * Polynomial.X + Polynomial.C K₄
  have hmapL :
      (collectiveLaplacian W₀).map Polynomial.C =
        Matrix.fromBlocks (-1 : Matrix (Fin 3) (Fin 3) (Polynomial ℝ)) 0
          (W₀.map Polynomial.C) (-1 : Matrix (Fin m) (Fin m) (Polynomial ℝ)) := by
    rw [collectiveLaplacian_eq_fromBlocks, Matrix.fromBlocks_map]
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  have hkr :
      ((Polynomial.X ^ 4 : Polynomial ℝ) •
          (1 : Matrix (Fin 3 × AgentIdx m) (Fin 3 × AgentIdx m) (Polynomial ℝ)) -
        q • ((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ collectiveLaplacian W₀).map Polynomial.C) =
      (1 : Matrix (Fin 3) (Fin 3) (Polynomial ℝ)) ⊗ₖ
        ((Polynomial.X ^ 4 : Polynomial ℝ) • (1 : Matrix (AgentIdx m) (AgentIdx m) _) -
          q • (collectiveLaplacian W₀).map Polynomial.C) := by
    ext ⟨r₁, a₁⟩ ⟨r₂, a₂⟩
    by_cases hr : r₁ = r₂ <;> by_cases ha : a₁ = a₂ <;> simp [hr, ha]
  have hdet_sub : ∀ (γ : Type) [Fintype γ] [DecidableEq γ],
      ((Polynomial.X ^ 4 : Polynomial ℝ) • (1 : Matrix γ γ (Polynomial ℝ)) -
        q • (-1 : Matrix γ γ (Polynomial ℝ))).det =
        (Polynomial.X ^ 4 + q) ^ Fintype.card γ := fun γ _ _ ↦ by
    rw [smul_neg, sub_neg_eq_add, ← add_smul, Matrix.det_smul, Matrix.det_one, mul_one]
  rw [collectiveSysA_def, Matrix.charpoly_blockCompanion4, hkr, Matrix.det_kronecker,
    Matrix.det_one, one_pow, one_mul, Fintype.card_fin, hmapL,
    Matrix.det_sub_smul_of_blockLowerTriangular, hdet_sub (Fin 3), hdet_sub (Fin m),
    Fintype.card_fin, Fintype.card_fin, ← pow_add, ← pow_mul, Nat.mul_comm (3 + m) 3]
  congr 1; dsimp [q]; ring

/-- Minimal four-inequality quartic Routh–Hurwitz criterion for `collectiveSysA`. -/
theorem isHurwitzStable_collectiveSysA_iff {m : ℕ} (K₁ K₂ K₃ K₄ : ℝ)
    (W₀ : Matrix (Fin m) (Fin 3) ℝ) :
    (collectiveSysA K₁ K₂ K₃ K₄ W₀).IsHurwitzStable ↔
      0 < K₁ ∧ 0 < K₃ ∧ 0 < K₄ ∧ K₁ ^ 2 * K₄ < (K₁ * K₂ - K₃) * K₃ :=
  Matrix.isHurwitzStable_iff_of_quartic_pow (by omega) K₁ K₂ K₃ K₄
    (charpoly_collectiveSysA K₁ K₂ K₃ K₄ W₀)

end CollectiveStateSpace

section MeasurementAndObservability

/-- Row index type for the single-coordinate measurement matrix `C₀`: `3` leader absolute rows
and `3 * m` follower relative-measurement rows `(i, k)`. -/
abbrev MeasRowIdx (m : ℕ) : Type := Fin 3 ⊕ (Fin m × Fin 3)

/-- Cardinality of `MeasRowIdx m` is `3 * (m + 1)`, matching `3 * (N - 2)` for `N = 3 + m`. -/
theorem card_measRowIdx (m : ℕ) : Fintype.card (MeasRowIdx m) = 3 * (m + 1) := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; ring

/-- Single-coordinate measurement matrix `C₀` on `MeasRowIdx m × AgentIdx m`, recording leader
positions on `Sum.inl j` and relative displacements `r (nbr i k) - r (Sum.inr i)` on
`Sum.inr (i, k)`. -/
def measMatrixC₀ {m : ℕ} (nbr : Fin m → Fin 3 → AgentIdx m) :
    Matrix (MeasRowIdx m) (AgentIdx m) ℝ :=
  Matrix.of fun r a ↦
    match r with
    | Sum.inl j => if a = Sum.inl j then 1 else 0
    | Sum.inr (i, k) => (if a = nbr i k then 1 else 0) - (if a = Sum.inr i then 1 else 0)

lemma measMatrixC₀_def {m : ℕ} (nbr : Fin m → Fin 3 → AgentIdx m) :
    measMatrixC₀ nbr = Matrix.of fun r a ↦
      match r with
      | Sum.inl j => if a = Sum.inl j then 1 else 0
      | Sum.inr (i, k) =>
        (if a = nbr i k then 1 else 0) - (if a = Sum.inr i then 1 else 0) := by rfl

@[simp, grind =] theorem measMatrixC₀_apply_inl {m : ℕ} (nbr : Fin m → Fin 3 → AgentIdx m)
    (j : Fin 3) (a : AgentIdx m) :
    measMatrixC₀ nbr (Sum.inl j) a = if a = Sum.inl j then 1 else 0 := by rfl
@[simp, grind =] theorem measMatrixC₀_apply_inr {m : ℕ} (nbr : Fin m → Fin 3 → AgentIdx m)
    (i : Fin m) (k : Fin 3) (a : AgentIdx m) :
    measMatrixC₀ nbr (Sum.inr (i, k)) a =
      (if a = nbr i k then 1 else 0) - (if a = Sum.inr i then 1 else 0) := by rfl
@[simp, grind =] theorem measMatrixC₀_mulVec_inl {m : ℕ} (nbr : Fin m → Fin 3 → AgentIdx m)
    (v : AgentIdx m → ℝ) (j : Fin 3) :
    (measMatrixC₀ nbr *ᵥ v) (Sum.inl j) = v (Sum.inl j) := by
  simp [Matrix.mulVec, dotProduct]
@[simp, grind =] theorem measMatrixC₀_mulVec_inr {m : ℕ} (nbr : Fin m → Fin 3 → AgentIdx m)
    (v : AgentIdx m → ℝ) (i : Fin m) (k : Fin 3) :
    (measMatrixC₀ nbr *ᵥ v) (Sum.inr (i, k)) = v (nbr i k) - v (Sum.inr i) := by
  simp [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]

/-- Collective output matrix `C_SYS = I₄ ⊗ₖ (I₃ ⊗ₖ C₀)`. -/
def measMatrixC {m : ℕ} (nbr : Fin m → Fin 3 → AgentIdx m) :
    Matrix (Fin 4 × (Fin 3 × MeasRowIdx m)) (Fin 4 × (Fin 3 × AgentIdx m)) ℝ :=
  (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ ((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ measMatrixC₀ nbr)

lemma measMatrixC_def {m : ℕ} (nbr : Fin m → Fin 3 → AgentIdx m) :
    measMatrixC nbr =
      (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ measMatrixC₀ nbr) := by rfl

/-- Coordinate action of `measMatrixC nbr *ᵥ v` decomposes blockwise into `measMatrixC₀ nbr *ᵥ`. -/
theorem measMatrixC_mulVec_apply {m : ℕ} (nbr : Fin m → Fin 3 → AgentIdx m)
    (v : Fin 4 × (Fin 3 × AgentIdx m) → ℝ) (r : Fin 4) (c : Fin 3) (x : MeasRowIdx m) :
    (measMatrixC nbr *ᵥ v) (r, (c, x)) =
      (measMatrixC₀ nbr *ᵥ (fun a ↦ v (r, (c, a)))) x := by
  rw [measMatrixC_def]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]

/-- Equivalence identifying `measMatrixC nbr` with `(1 : Matrix (Fin 12) (Fin 12) ℝ) ⊗ₖ
measMatrixC₀ nbr` under `finProdFinEquiv` and product associativity. -/
theorem reindex_one_kronecker_measMatrixC₀ {m : ℕ} (nbr : Fin m → Fin 3 → AgentIdx m) :
    Matrix.reindex
        ((finProdFinEquiv.symm.prodCongr (Equiv.refl (MeasRowIdx m))).trans
          (Equiv.prodAssoc (Fin 4) (Fin 3) (MeasRowIdx m)))
        ((finProdFinEquiv.symm.prodCongr (Equiv.refl (AgentIdx m))).trans
          (Equiv.prodAssoc (Fin 4) (Fin 3) (AgentIdx m)))
        ((1 : Matrix (Fin 12) (Fin 12) ℝ) ⊗ₖ measMatrixC₀ nbr) =
      measMatrixC nbr := by
  ext ⟨r₁, c₁, x₁⟩ ⟨r₂, c₂, x₂⟩
  by_cases hr : r₁ = r₂ <;> by_cases hc : c₁ = c₂ <;> simp [measMatrixC_def, hr, hc]

/-- Every follower `i : Fin m` is reachable from some leader `j : Fin 3` by following directed
edges `nbr fi k → Sum.inr fi`. -/
def IsLeaderReachableByNbr {m : ℕ} (nbr : Fin m → Fin 3 → AgentIdx m) : Prop :=
  ∀ i : Fin m, ∃ j : Fin 3,
    Relation.ReflTransGen
      (fun u v ↦ ∃ (fi : Fin m) (k : Fin 3), v = Sum.inr fi ∧ u = nbr fi k)
      (Sum.inl j) (Sum.inr i)

lemma isLeaderReachableByNbr_def {m : ℕ} (nbr : Fin m → Fin 3 → AgentIdx m) :
    IsLeaderReachableByNbr nbr =
      (∀ i : Fin m, ∃ j : Fin 3,
        Relation.ReflTransGen
          (fun u v ↦ ∃ (fi : Fin m) (k : Fin 3), v = Sum.inr fi ∧ u = nbr fi k)
          (Sum.inl j) (Sum.inr i)) := by rfl

@[simp, grind =] theorem isLeaderReachableByNbr_iff {m : ℕ} (nbr : Fin m → Fin 3 → AgentIdx m) :
    IsLeaderReachableByNbr nbr ↔
      ∀ i : Fin m, ∃ j : Fin 3,
        Relation.ReflTransGen
          (fun u v ↦ ∃ (fi : Fin m) (k : Fin 3), v = Sum.inr fi ∧ u = nbr fi k)
          (Sum.inl j) (Sum.inr i) := .rfl

/-- Trivial-kernel theorem for `measMatrixC₀`: under leader reachability, `C₀ *ᵥ v = 0 → v = 0`.
-/
theorem measMatrixC₀_mulVec_eq_zero {m : ℕ} {nbr : Fin m → Fin 3 → AgentIdx m}
    (hreach : IsLeaderReachableByNbr nbr) {v : AgentIdx m → ℝ}
    (hv : measMatrixC₀ nbr *ᵥ v = 0) : v = 0 := by
  have hlead : ∀ j : Fin 3, v (Sum.inl j) = 0 := fun j ↦ by
    simpa [measMatrixC₀_mulVec_inl] using congrFun hv (Sum.inl j)
  have hstep : ∀ (fi : Fin m) (k : Fin 3), v (nbr fi k) = v (Sum.inr fi) := fun fi k ↦
    sub_eq_zero.mp (by simpa [measMatrixC₀_mulVec_inr] using congrFun hv (Sum.inr (fi, k)))
  have hwalk : ∀ {u w : AgentIdx m},
      Relation.ReflTransGen
        (fun a b ↦ ∃ (fi : Fin m) (k : Fin 3), b = Sum.inr fi ∧ a = nbr fi k) u w →
      v u = v w := by
    intro u w h
    induction h with
    | refl => rfl
    | tail _ hbc ih => rcases hbc with ⟨fi, k, rfl, rfl⟩; exact ih.trans (hstep fi k)
  ext a
  rcases a with j | i
  · exact hlead j
  · obtain ⟨j, hj⟩ := hreach i; rw [← hwalk hj, hlead j]; rfl

/-- Injectivity of `(measMatrixC₀ nbr).mulVec` under `IsLeaderReachableByNbr nbr`. -/
theorem measMatrixC₀_mulVec_injective {m : ℕ} {nbr : Fin m → Fin 3 → AgentIdx m}
    (hreach : IsLeaderReachableByNbr nbr) : Function.Injective (measMatrixC₀ nbr).mulVec := by
  intro u v huv; rw [← sub_eq_zero]
  refine measMatrixC₀_mulVec_eq_zero hreach ?_
  rw [Matrix.mulVec_sub, huv, sub_self]

/-- Trivial-kernel theorem for `measMatrixC`: under leader reachability,
`C_SYS *ᵥ v = 0 → v = 0`. -/
theorem measMatrixC_mulVec_eq_zero {m : ℕ} {nbr : Fin m → Fin 3 → AgentIdx m}
    (hreach : IsLeaderReachableByNbr nbr) {v : Fin 4 × (Fin 3 × AgentIdx m) → ℝ}
    (hv : measMatrixC nbr *ᵥ v = 0) : v = 0 := by
  ext ⟨r, c, a⟩
  have hrc : measMatrixC₀ nbr *ᵥ (fun b ↦ v (r, (c, b))) = 0 := by
    ext x; rw [← measMatrixC_mulVec_apply]; exact congrFun hv (r, (c, x))
  exact congrFun (measMatrixC₀_mulVec_eq_zero hreach hrc) a

/-- Injectivity of `(measMatrixC nbr).mulVec` under `IsLeaderReachableByNbr nbr`. -/
theorem measMatrixC_mulVec_injective {m : ℕ} {nbr : Fin m → Fin 3 → AgentIdx m}
    (hreach : IsLeaderReachableByNbr nbr) : Function.Injective (measMatrixC nbr).mulVec := by
  intro u v huv; rw [← sub_eq_zero]
  refine measMatrixC_mulVec_eq_zero hreach ?_
  rw [Matrix.mulVec_sub, huv, sub_self]

/-- Literal entrywise definition of `C₀ ∈ ℝ^{3(N-2) × N}` from `mainECC.tex` lines 313–318. -/
noncomputable def paperLiteralC₀ {m : ℕ} (G : Digraph (Fin (3 + m))) :
    Matrix (Fin (3 * (m + 1))) (Fin (3 + m)) ℝ := by
  classical
  exact Matrix.of fun i j ↦
    if i.val = j.val ∧ j.val < 3 then 1
    else if h : i.val < 3 + m then
      if 3 ≤ j.val ∧ G.Adj j ⟨i.val, h⟩ then 1
      else if 3 ≤ j.val ∧ i.val = j.val then -1 else 0
    else 0

/-- Statement discrepancy in the literal `C₀` definition: for every `m ≥ 1` (`N = 3 + m`), the
row range `N ≤ r < 3(N - 2)` is nonempty and every such row of `paperLiteralC₀ G` is zero. -/
theorem erratum_literalC₀_rows_zero {m : ℕ} (hm : 1 ≤ m) (G : Digraph (Fin (3 + m))) :
    (∃ r : Fin (3 * (m + 1)), 3 + m ≤ r.val) ∧
      ∀ (r : Fin (3 * (m + 1))), 3 + m ≤ r.val → ∀ j : Fin (3 + m),
        paperLiteralC₀ G r j = 0 := by
  refine ⟨⟨⟨3 + m, by omega⟩, le_rfl⟩, fun r hr j ↦ ?_⟩
  rw [paperLiteralC₀]; dsimp only [Matrix.of_apply]
  split_ifs <;> first | exfalso; omega | rfl

end MeasurementAndObservability

section ErrorDynamics

/-- Block-diagonal extension matrix `diag(I₃ ⊗ₖ H, I₃ ⊗ₖ H, I₃ ⊗ₖ H, I₃ ⊗ₖ H)` mapping the
leader 4-jet `Fin 4 × (Fin 3 × Fin 3) → ℝ` into the collective state space. -/
noncomputable def blockDiag4H {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ) :
    Matrix (Fin 4 × (Fin 3 × AgentIdx m)) (Fin 4 × (Fin 3 × Fin 3)) ℝ :=
  (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ
    ((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ followerExtensionMatrix W₀)

lemma blockDiag4H_def {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ) :
    blockDiag4H W₀ = (1 : Matrix (Fin 4) (Fin 4) ℝ) ⊗ₖ
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ followerExtensionMatrix W₀) := by rfl

/-- Blockwise action of `blockDiag4H W₀` on a 4-jet vector. -/
theorem blockDiag4H_mulVec {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ)
    (v : Fin 4 × (Fin 3 × Fin 3) → ℝ) (r : Fin 4) (i : Fin 3 × AgentIdx m) :
    (blockDiag4H W₀ *ᵥ v) (r, i) =
      (((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ followerExtensionMatrix W₀) *ᵥ
        (fun j ↦ v (r, j))) i := by
  rw [blockDiag4H_def]
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]

/-- Derivative-shift operator on 4-jets: `(s₀, s₁, s₂, s₃) ↦ (s₁, s₂, s₃, s₄)`. -/
def shiftJet4 {α : Type*} (s : Fin 4 × α → ℝ) (s₄ : α → ℝ) : Fin 4 × α → ℝ :=
  fun (r, j) ↦ match r with | 0 => s (1, j) | 1 => s (2, j) | 2 => s (3, j) | 3 => s₄ j

lemma shiftJet4_def {α : Type*} (s : Fin 4 × α → ℝ) (s₄ : α → ℝ) :
    shiftJet4 s s₄ = fun (r, j) ↦
      match r with | 0 => s (1, j) | 1 => s (2, j) | 2 => s (3, j) | 3 => s₄ j := by rfl

@[simp, grind =] theorem shiftJet4_apply_zero {α : Type*} (s : Fin 4 × α → ℝ) (s₄ : α → ℝ)
    (j : α) : shiftJet4 s s₄ (0, j) = s (1, j) := by rfl
@[simp, grind =] theorem shiftJet4_apply_one {α : Type*} (s : Fin 4 × α → ℝ) (s₄ : α → ℝ)
    (j : α) : shiftJet4 s s₄ (1, j) = s (2, j) := by rfl
@[simp, grind =] theorem shiftJet4_apply_two {α : Type*} (s : Fin 4 × α → ℝ) (s₄ : α → ℝ)
    (j : α) : shiftJet4 s s₄ (2, j) = s (3, j) := by rfl
@[simp, grind =] theorem shiftJet4_apply_three {α : Type*} (s : Fin 4 × α → ℝ) (s₄ : α → ℝ)
    (j : α) : shiftJet4 s s₄ (3, j) = s₄ j := by rfl

/-- Error-dynamics forcing vector `(0, 0, 0, (I₃ ⊗ₖ H) *ᵥ s₄)` in `Fin 4 × (Fin 3 × AgentIdx m)`.
-/
noncomputable def errorForcingVec {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ)
    (s₄ : Fin 3 × Fin 3 → ℝ) : Fin 4 × (Fin 3 × AgentIdx m) → ℝ :=
  fun (r, i) ↦
    match r with
    | 3 => (((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ followerExtensionMatrix W₀) *ᵥ s₄) i
    | _ => 0

lemma errorForcingVec_def {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ) (s₄ : Fin 3 × Fin 3 → ℝ) :
    errorForcingVec W₀ s₄ = fun (r, i) ↦
      match r with
      | 3 => (((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ followerExtensionMatrix W₀) *ᵥ s₄) i
      | _ => 0 := by rfl

@[simp, grind =] theorem errorForcingVec_apply_zero {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ)
    (s₄ : Fin 3 × Fin 3 → ℝ) (i : Fin 3 × AgentIdx m) : errorForcingVec W₀ s₄ (0, i) = 0 := by rfl
@[simp, grind =] theorem errorForcingVec_apply_one {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ)
    (s₄ : Fin 3 × Fin 3 → ℝ) (i : Fin 3 × AgentIdx m) : errorForcingVec W₀ s₄ (1, i) = 0 := by rfl
@[simp, grind =] theorem errorForcingVec_apply_two {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ)
    (s₄ : Fin 3 × Fin 3 → ℝ) (i : Fin 3 × AgentIdx m) : errorForcingVec W₀ s₄ (2, i) = 0 := by rfl
@[simp, grind =] theorem errorForcingVec_apply_three {m : ℕ} (W₀ : Matrix (Fin m) (Fin 3) ℝ)
    (s₄ : Fin 3 × Fin 3 → ℝ) (i : Fin 3 × AgentIdx m) :
    errorForcingVec W₀ s₄ (3, i) =
      (((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ followerExtensionMatrix W₀) *ᵥ s₄) i := by rfl

private lemma hasDerivAt_mulVec_const {ι κ : Type*} [Fintype κ] (M : Matrix ι κ ℝ)
    {f : ℝ → κ → ℝ} {f' : κ → ℝ} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ M *ᵥ f s) (M *ᵥ f') t := by
  refine hasDerivAt_pi.2 fun i ↦ ?_
  have hcoord : ∀ j, HasDerivAt (fun s ↦ f s j) (f' j) t := hasDerivAt_pi.1 hf
  simpa only [Matrix.mulVec, dotProduct] using
    HasDerivAt.fun_sum fun j _ ↦ (hcoord j).const_mul (M i j)

private lemma kronecker_collectiveLaplacian_mulVec_followerExtension {m : ℕ}
    (W₀ : Matrix (Fin m) (Fin 3) ℝ) (v : Fin 3 × Fin 3 → ℝ) :
    ((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ collectiveLaplacian W₀) *ᵥ
        (((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ followerExtensionMatrix W₀) *ᵥ v) =
      -((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ leaderInputMatrix m) *ᵥ v := by
  rw [Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    collectiveLaplacian_mul_followerExtensionMatrix]
  ext ⟨c, a⟩; simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

private lemma collectiveError_deriv_identity {m : ℕ} (K₁ K₂ K₃ K₄ : ℝ)
    (W₀ : Matrix (Fin m) (Fin 3) ℝ) (x : Fin 4 × (Fin 3 × AgentIdx m) → ℝ)
    (s : Fin 4 × (Fin 3 × Fin 3) → ℝ) (s₄ : Fin 3 × Fin 3 → ℝ) :
    (collectiveSysA K₁ K₂ K₃ K₄ W₀ *ᵥ x + collectiveSysB K₁ K₂ K₃ K₄ m *ᵥ s) -
        blockDiag4H W₀ *ᵥ shiftJet4 s s₄ =
      collectiveSysA K₁ K₂ K₃ K₄ W₀ *ᵥ (x - blockDiag4H W₀ *ᵥ s) -
        errorForcingVec W₀ s₄ := by
  ext ⟨r, i⟩
  revert r
  refine fin4_forall ?_ ?_ ?_ ?_
  · simp [collectiveSysA_mulVec, collectiveSysB_mulVec, blockDiag4H_mulVec]
  · simp [collectiveSysA_mulVec, collectiveSysB_mulVec, blockDiag4H_mulVec]
  · simp [collectiveSysA_mulVec, collectiveSysB_mulVec, blockDiag4H_mulVec]
  · simp only [Pi.sub_apply, Pi.add_apply, collectiveSysA_mulVec, collectiveSysB_mulVec,
      blockDiag4H_mulVec, shiftJet4_apply_three, errorForcingVec_apply_three]
    have hsub : ∀ q : Fin 4,
        (fun j ↦ x (q, j) -
          (((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ followerExtensionMatrix W₀) *ᵥ
            fun k ↦ s (q, k)) j) =
          (fun j ↦ x (q, j)) -
            (((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ followerExtensionMatrix W₀) *ᵥ
              fun k ↦ s (q, k)) := fun _ ↦ rfl
    have hcancel : ∀ q : Fin 4,
        ((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ collectiveLaplacian W₀) *ᵥ
            (((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ followerExtensionMatrix W₀) *ᵥ
              fun k ↦ s (q, k)) =
          -(((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ leaderInputMatrix m) *ᵥ
            fun k ↦ s (q, k)) := fun q ↦ by
      simpa [Matrix.neg_mulVec] using
        kronecker_collectiveLaplacian_mulVec_followerExtension W₀ (fun k ↦ s (q, k))
    simp only [hsub, Matrix.mulVec_sub, hcancel, sub_neg_eq_add,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- **Exact tracking-error ODE**: if `X_jet` solves the collective state-space system
`Ẋ_jet = A_SYS X_jet + B_SYS S_jet` at `t` and `S_jet` has derivative `shiftJet4 (S_jet t) (S₄ t)`,
then `E_jet := fun τ ↦ X_jet τ - blockDiag4H W₀ *ᵥ S_jet τ` satisfies
`HasDerivAt E_jet (A_SYS *ᵥ E_jet t - errorForcingVec W₀ (S₄ t)) t`. -/
theorem hasDerivAt_collectiveError {m : ℕ} (K₁ K₂ K₃ K₄ : ℝ) (W₀ : Matrix (Fin m) (Fin 3) ℝ)
    {X_jet : ℝ → Fin 4 × (Fin 3 × AgentIdx m) → ℝ}
    {S_jet : ℝ → Fin 4 × (Fin 3 × Fin 3) → ℝ} {S₄ : ℝ → Fin 3 × Fin 3 → ℝ} {t : ℝ}
    (hX : HasDerivAt X_jet
      (collectiveSysA K₁ K₂ K₃ K₄ W₀ *ᵥ X_jet t + collectiveSysB K₁ K₂ K₃ K₄ m *ᵥ S_jet t) t)
    (hS : HasDerivAt S_jet (shiftJet4 (S_jet t) (S₄ t)) t) :
    HasDerivAt (fun τ ↦ X_jet τ - blockDiag4H W₀ *ᵥ S_jet τ)
      (collectiveSysA K₁ K₂ K₃ K₄ W₀ *ᵥ (X_jet t - blockDiag4H W₀ *ᵥ S_jet t) -
        errorForcingVec W₀ (S₄ t)) t := by
  refine (hX.sub (hasDerivAt_mulVec_const (blockDiag4H W₀) hS)).congr_deriv ?_
  exact collectiveError_deriv_identity K₁ K₂ K₃ K₄ W₀ (X_jet t) (S_jet t) (S₄ t)

/-- Statement discrepancy in the error-vector definition (`mainECC.tex:329`): the measurement
output `Y(t)` has dimension `36 * (N - 2)`, whereas `Y_d(t)` has dimension `3 * N`, and these
never match for any `N ≥ 1` (nor on `Fin 4 × (Fin 3 × MeasRowIdx m)` vs `Fin 3 × AgentIdx m`). -/
theorem erratum_errorVec_dim_mismatch :
    (∀ N : ℕ, 1 ≤ N → 36 * (N - 2) ≠ 3 * N) ∧
      ∀ m : ℕ,
        Fintype.card (Fin 4 × (Fin 3 × MeasRowIdx m)) = 36 * (m + 1) ∧
        Fintype.card (Fin 3 × AgentIdx m) = 3 * (3 + m) ∧
        Fintype.card (Fin 4 × (Fin 3 × MeasRowIdx m)) ≠ Fintype.card (Fin 3 × AgentIdx m) := by
  refine ⟨fun N hN ↦ by omega, fun m ↦ ?_⟩
  have hY : Fintype.card (Fin 4 × (Fin 3 × MeasRowIdx m)) = 36 * (m + 1) := by
    rw [Fintype.card_prod, Fintype.card_prod, card_measRowIdx]; simp; ring
  have hYd : Fintype.card (Fin 3 × AgentIdx m) = 3 * (3 + m) := by simp [Fintype.card_sum]
  exact ⟨hY, hYd, by omega⟩

/-- Statement discrepancy in the error-dynamics forcing term (`mainECC.tex:347`):
1. For every `m ≥ 1`, `I₃ ⊗ₖ Hᵀ` has `9` rows rather than the `3 * (3 + m)` rows of `I₃ ⊗ₖ H`.
2. Even when `m = 0` (`N = 3`), where `AgentIdx 0 ≃ Fin 3`, the literal `+ (I₃ ⊗ₖ Hᵀ) *ᵥ S₄`
   has the opposite sign from `- (I₃ ⊗ₖ H) *ᵥ S₄` for every nonzero `S₄`. -/
theorem erratum_errorDynamics_HT_dim_and_sign :
    (∀ {m : ℕ}, 1 ≤ m → ∀ (_ : Matrix (Fin m) (Fin 3) ℝ),
      Fintype.card (Fin 3 × Fin 3) = 9 ∧
      Fintype.card (Fin 3 × AgentIdx m) = 3 * (3 + m) ∧
      Fintype.card (Fin 3 × Fin 3) ≠ Fintype.card (Fin 3 × AgentIdx m)) ∧
    (∀ (W₀ : Matrix (Fin 0) (Fin 3) ℝ) (S₄ : Fin 3 × Fin 3 → ℝ), S₄ ≠ 0 →
      let e : Fin 3 × AgentIdx 0 ≃ Fin 3 × Fin 3 :=
        (Equiv.refl (Fin 3)).prodCongr (Equiv.sumEmpty (Fin 3) (Fin 0))
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ (followerExtensionMatrix W₀)ᵀ) *ᵥ (S₄ ∘ e) ≠
        fun ij ↦ -(((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ followerExtensionMatrix W₀) *ᵥ S₄)
          (e.symm ij)) := by
  refine ⟨fun {m} hm _ ↦ ?_, fun W₀ S₄ hS₄ heq ↦ ?_⟩
  · have h9 : Fintype.card (Fin 3 × Fin 3) = 9 := by simp
    have hN : Fintype.card (Fin 3 × AgentIdx m) = 3 * (3 + m) := by simp [Fintype.card_sum]
    exact ⟨h9, hN, by omega⟩
  · have hL : ∀ c j : Fin 3,
        (((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ (followerExtensionMatrix W₀)ᵀ) *ᵥ
          (S₄ ∘ ((Equiv.refl (Fin 3)).prodCongr (Equiv.sumEmpty (Fin 3) (Fin 0))))) (c, j) =
          S₄ (c, j) := fun c j ↦ by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Fintype.sum_sum_type,
        Matrix.one_apply]
    have hR : ∀ c j : Fin 3,
        (((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ followerExtensionMatrix W₀) *ᵥ S₄)
          (((Equiv.refl (Fin 3)).prodCongr (Equiv.sumEmpty (Fin 3) (Fin 0))).symm (c, j)) =
          S₄ (c, j) := fun c j ↦ by
      simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.one_apply]
    apply hS₄; ext ⟨c, j⟩
    have hij := congrFun heq (c, j)
    rw [hL c j, hR c j] at hij
    dsimp only [Pi.zero_apply]; linarith

end ErrorDynamics

section Witness

/-- Concrete barycentric weight submatrix `W₀` for `witnessLeaders` and `witnessFollowers`. -/
noncomputable def witnessW₀ : Matrix (Fin 2) (Fin 3) ℝ :=
  barycentricWeightSubmatrix witnessLeaders witnessFollowers

lemma witnessW₀_def :
    witnessW₀ = barycentricWeightSubmatrix witnessLeaders witnessFollowers := by rfl

/-- All followers in `witnessNbr` are reachable from leader `0`. -/
theorem isLeaderReachableByNbr_witnessNbr : IsLeaderReachableByNbr witnessNbr := by
  intro i
  fin_cases i
  · exact ⟨0, Relation.ReflTransGen.single ⟨0, 0, rfl, by simp [witnessNbr_zero]⟩⟩
  · exact ⟨0, Relation.ReflTransGen.single ⟨1, 0, rfl, by simp [witnessNbr_one]⟩⟩

private def witnessS₄₀ : Fin 3 × Fin 3 → ℝ := fun _ ↦ 1

private noncomputable def witnessSJet (τ : ℝ) : Fin 4 × (Fin 3 × Fin 3) → ℝ
  | (0, j) => (τ ^ 4 / 24) * witnessS₄₀ j
  | (1, j) => (τ ^ 3 / 6) * witnessS₄₀ j
  | (2, j) => (τ ^ 2 / 2) * witnessS₄₀ j
  | (3, j) => τ * witnessS₄₀ j

private noncomputable def witnessEConst : Fin 4 × (Fin 3 × AgentIdx 2) → ℝ
  | (0, i) => ((1 / 35 : ℝ) •
      (((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ (collectiveLaplacian witnessW₀)⁻¹) *ᵥ
        (((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ followerExtensionMatrix witnessW₀) *ᵥ
          witnessS₄₀))) i
  | (_, _) => 0

private lemma hasDerivAt_witnessSJet (t : ℝ) :
    HasDerivAt witnessSJet (shiftJet4 (witnessSJet t) witnessS₄₀) t := by
  refine hasDerivAt_pi.2 fun ⟨r, j⟩ ↦ ?_; revert r
  refine fin4_forall ?_ ?_ ?_ ?_
  · refine (((hasDerivAt_id t).fun_pow 4).div_const 24 |>.mul_const (witnessS₄₀ j)).congr_deriv ?_
    simp only [id_eq, shiftJet4_apply_zero, witnessSJet]; ring
  · refine (((hasDerivAt_id t).fun_pow 3).div_const 6 |>.mul_const (witnessS₄₀ j)).congr_deriv ?_
    simp only [id_eq, shiftJet4_apply_one, witnessSJet]; ring
  · refine (((hasDerivAt_id t).fun_pow 2).div_const 2 |>.mul_const (witnessS₄₀ j)).congr_deriv ?_
    simp only [id_eq, shiftJet4_apply_two, witnessSJet]; ring
  · refine ((hasDerivAt_id t).mul_const (witnessS₄₀ j)).congr_deriv ?_
    simp only [shiftJet4_apply_three, one_mul]

private lemma witness_forced_equilibrium :
    collectiveSysA 10 35 50 35 witnessW₀ *ᵥ witnessEConst =
      errorForcingVec witnessW₀ witnessS₄₀ := by
  let v := ((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ followerExtensionMatrix witnessW₀) *ᵥ witnessS₄₀
  have hMA :
      ((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ collectiveLaplacian witnessW₀) *ᵥ
        (fun j ↦ witnessEConst (0, j)) = (1 / 35 : ℝ) • v := by
    change ((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ collectiveLaplacian witnessW₀) *ᵥ
      ((1 / 35 : ℝ) • (((1 : Matrix (Fin 3) (Fin 3) ℝ) ⊗ₖ (collectiveLaplacian witnessW₀)⁻¹) *ᵥ
        v)) = (1 / 35 : ℝ) • v
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
      collectiveLaplacian_mul_inv, Matrix.one_kronecker_one, Matrix.one_mulVec]
  ext ⟨r, i⟩; revert r
  refine fin4_forall ?_ ?_ ?_ ?_
  · simp only [collectiveSysA_mulVec]; rfl
  · simp only [collectiveSysA_mulVec]; rfl
  · simp only [collectiveSysA_mulVec]; rfl
  · have hf1 : (fun j ↦ witnessEConst (1, j)) = 0 := rfl
    have hf2 : (fun j ↦ witnessEConst (2, j)) = 0 := rfl
    have hf3 : (fun j ↦ witnessEConst (3, j)) = 0 := rfl
    simp only [collectiveSysA_mulVec, hf1, hf2, hf3, Matrix.mulVec_zero, smul_zero, add_zero,
      hMA, errorForcingVec_apply_three]
    change (35 : ℝ) * ((1 / 35 : ℝ) * v i) = v i; ring

private noncomputable def witnessXJet (τ : ℝ) : Fin 4 × (Fin 3 × AgentIdx 2) → ℝ :=
  blockDiag4H witnessW₀ *ᵥ witnessSJet τ + witnessEConst

private lemma witness_forcing_ne_zero : errorForcingVec witnessW₀ witnessS₄₀ ≠ 0 := by
  intro h0
  have h00 := congrFun h0 (3, (0, Sum.inl 0))
  rw [errorForcingVec_apply_three, Matrix.mulVec, dotProduct] at h00
  simp only [witnessS₄₀, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.one_apply,
    followerExtensionMatrix_apply_inl, mul_one, ite_mul, zero_mul, one_mul, ↓reduceIte,
    Fin.sum_univ_three, Pi.zero_apply] at h00
  norm_num at h00

private lemma witness_xjet_deriv (t : ℝ) :
    HasDerivAt witnessXJet
      (collectiveSysA 10 35 50 35 witnessW₀ *ᵥ witnessXJet t +
        collectiveSysB 10 35 50 35 2 *ᵥ witnessSJet t) t := by
  refine ((hasDerivAt_mulVec_const (blockDiag4H witnessW₀)
    (hasDerivAt_witnessSJet t)).add_const witnessEConst).congr_deriv ?_
  have hid := collectiveError_deriv_identity 10 35 50 35 witnessW₀
    (witnessXJet t) (witnessSJet t) witnessS₄₀
  have hEX : witnessXJet t - blockDiag4H witnessW₀ *ᵥ witnessSJet t = witnessEConst :=
    add_sub_cancel_left _ _
  rw [hEX, witness_forced_equilibrium, sub_self] at hid
  exact (sub_eq_zero.mp hid).symm

private lemma witness_error_deriv (t : ℝ) :
    HasDerivAt (fun τ ↦ witnessXJet τ - blockDiag4H witnessW₀ *ᵥ witnessSJet τ)
      (collectiveSysA 10 35 50 35 witnessW₀ *ᵥ
          (witnessXJet t - blockDiag4H witnessW₀ *ᵥ witnessSJet t) -
        errorForcingVec witnessW₀ witnessS₄₀) t :=
  hasDerivAt_collectiveError (m := 2) 10 35 50 35 witnessW₀
    (X_jet := witnessXJet) (S_jet := witnessSJet) (S₄ := fun _ ↦ witnessS₄₀)
    (witness_xjet_deriv t) (hasDerivAt_witnessSJet t)

private lemma witness_w0_ne_zero : witnessW₀ ≠ 0 := by
  intro h0
  have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 3) ℝ ↦ M 0 0) h0
  rw [witnessW₀_def, barycentricWeightSubmatrix_apply,
    barycentricWeights_witnessFollowers_zero] at h00
  norm_num at h00

private lemma witness_hurwitz : (collectiveSysA 10 35 50 35 witnessW₀).IsHurwitzStable := by
  rw [isHurwitzStable_collectiveSysA_iff]; norm_num

private lemma witness_error_ne_zero (t : ℝ) :
    witnessXJet t - blockDiag4H witnessW₀ *ᵥ witnessSJet t ≠ 0 := by
  intro h0
  apply witness_forcing_ne_zero
  have hE0 : witnessEConst = 0 :=
    (add_sub_cancel_left (blockDiag4H witnessW₀ *ᵥ witnessSJet t) witnessEConst).symm.trans h0
  rw [← witness_forced_equilibrium, hE0, Matrix.mulVec_zero]

/-- Complete non-vacuity witness on `witnessLeaders`, `witnessFollowers`, `witnessNbr`, and gains
`(10, 35, 50, 35)`: establishes nonzero `witnessW₀`, leader reachability, injectivity of
`measMatrixC₀ witnessNbr` and `measMatrixC witnessNbr`, Hurwitz stability of `collectiveSysA`,
and an explicit non-zero forced trajectory solving the plant and repaired error ODEs. -/
theorem witness_collective_dynamics :
    witnessW₀ ≠ 0 ∧
      IsLeaderReachableByNbr witnessNbr ∧
      Function.Injective (measMatrixC₀ witnessNbr).mulVec ∧
      Function.Injective (measMatrixC witnessNbr).mulVec ∧
      (collectiveSysA 10 35 50 35 witnessW₀).IsHurwitzStable ∧
      ∃ (X_jet : ℝ → Fin 4 × (Fin 3 × AgentIdx 2) → ℝ)
        (S_jet : ℝ → Fin 4 × (Fin 3 × Fin 3) → ℝ) (S₄ : ℝ → Fin 3 × Fin 3 → ℝ),
        (∀ t, HasDerivAt S_jet (shiftJet4 (S_jet t) (S₄ t)) t) ∧
        (∀ t, HasDerivAt X_jet
          (collectiveSysA 10 35 50 35 witnessW₀ *ᵥ X_jet t +
            collectiveSysB 10 35 50 35 2 *ᵥ S_jet t) t) ∧
        (∀ t, HasDerivAt (fun τ ↦ X_jet τ - blockDiag4H witnessW₀ *ᵥ S_jet τ)
          (collectiveSysA 10 35 50 35 witnessW₀ *ᵥ
              (X_jet t - blockDiag4H witnessW₀ *ᵥ S_jet t) -
            errorForcingVec witnessW₀ (S₄ t)) t) ∧
        (∀ t, errorForcingVec witnessW₀ (S₄ t) ≠ 0) ∧
        (∀ t, X_jet t - blockDiag4H witnessW₀ *ᵥ S_jet t ≠ 0) :=
  ⟨witness_w0_ne_zero, isLeaderReachableByNbr_witnessNbr,
    measMatrixC₀_mulVec_injective isLeaderReachableByNbr_witnessNbr,
    measMatrixC_mulVec_injective isLeaderReachableByNbr_witnessNbr, witness_hurwitz,
    ⟨witnessXJet, witnessSJet, fun _ ↦ witnessS₄₀, hasDerivAt_witnessSJet, witness_xjet_deriv,
      witness_error_deriv, fun _ ↦ witness_forcing_ne_zero, witness_error_ne_zero⟩⟩

end Witness

attribute [nolint defsWithUnderscore] barycentricWeightSubmatrix weightMatrix collectiveLaplacian
  leaderInputMatrix followerExtensionMatrix desiredConcatVec leaderDesiredStack collectiveSysA
  collectiveSysB MeasRowIdx measMatrixC₀ measMatrixC IsLeaderReachableByNbr paperLiteralC₀
  blockDiag4H shiftJet4 errorForcingVec witnessW₀

end Papers.arxiv_2111_05821
