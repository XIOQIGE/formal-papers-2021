module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linjian Ma, Chao Yang, "Low Rank
   Approximation in Simulations of Quantum Algorithms", arXiv:2104.11396 (v1),
   https://arxiv.org/abs/2104.11396. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.QuantumQuery.PhaseEstimation
public import PaperLib.LinearAlgebra.Matrix.KhatriRao.Factorization
public import PaperLib.LinearAlgebra.QuantumInformation.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Matrix.Circulant
public import Papers.arxiv_2104_11396.QFT

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kronecker-Sum CP Rank, Coined 1D Quantum Walk, and General Szegedy Quantum Walk

This module formalizes the shared operator and Hilbert-space infrastructure of `arXiv:2104.11396v1`
(Section 4, eq. 4.1 and Section 7.0, eqs. 7.1–7.9) under standard Lean axioms:
1. Kronecker-sum operators `kronProdOp`, `kronOpEval` and `cpRank_kronOpEval_le` (`low-rank.tex`).
2. Cyclic shifts `leftShiftMat`, `rightShiftMat` and coined 1D quantum walk `coinedWalk1D`
   (`qwalk.tex` eqs. 7.1–7.2).
3. General Szegedy quantum walk (`Matrix.IsColStochastic`, `EdgeSpace`, `edgeKet`, `szegedyPhi`,
   `szegedyEdgeState`, `szegedySwap`, `szegedyDiffuser`, `szegedyWalk`, `szegedyOracle`,
   `szegedySearch`, `graphTransitionMatrix`) and the two-register bridge `twoRegEquivEdge`.

## Main declarations

- `Papers.arxiv_2104_11396.kronProdOp`, `Papers.arxiv_2104_11396.kronOpEval`,
  `Papers.arxiv_2104_11396.cpRank_kronOpEval_le`.
- `Papers.arxiv_2104_11396.leftShiftMat`, `Papers.arxiv_2104_11396.rightShiftMat`,
  `Papers.arxiv_2104_11396.coinedWalk1DMat`, `Papers.arxiv_2104_11396.coinedWalk1D`.
- `Papers.arxiv_2104_11396.EdgeSpace`, `Papers.arxiv_2104_11396.edgeKet`,
  `Papers.arxiv_2104_11396.szegedyPhi`, `Papers.arxiv_2104_11396.szegedyEdgeState`,
  `Papers.arxiv_2104_11396.szegedySwap`, `Papers.arxiv_2104_11396.szegedyDiffuser`,
  `Papers.arxiv_2104_11396.szegedyWalk`, `Papers.arxiv_2104_11396.szegedyOracle`,
  `Papers.arxiv_2104_11396.szegedySearch`, `Papers.arxiv_2104_11396.graphTransitionMatrix`,
  `Papers.arxiv_2104_11396.twoRegEquivEdge`.

## Source correspondence

- `low-rank.tex` (`\label{sec:lowrank}`, eq. 4.1): `kronProdOp`,
  `kronOpEval`, `kronOpEval_pureQubitState`, `cpRank_kronOpEval_le`.
- `qwalk.tex` (`\label{sec:qwalk}`, eqs. 7.1–7.9):
  `leftShiftMat`, `rightShiftMat`, `coinedWalk1DMat`, `coinedWalk1D`, `EdgeSpace`, `szegedyPhi`,
  `szegedyEdgeState`, `szegedySwap`, `szegedyDiffuser`, `szegedyWalk`, `szegedyOracle`,
  `szegedySearch`, `graphTransitionMatrix`, `twoRegEquivEdge`.

## Formalization Notes
None in this module.
-/

public section

namespace Matrix
export PaperLib.Matrix (IsColStochastic isColStochastic_iff)
end Matrix

namespace Papers.arxiv_2104_11396

open QuantumInformation
open scoped InnerProductSpace Matrix Kronecker TensorProduct

/-! ### 1. Kronecker-sum multi-qubit operators and CP rank -/

/-- Single Kronecker product operator $\bigotimes_{i=0}^{n-1} M_i$ acting on `QubitSpace n`. -/
noncomputable def kronProdOp {n : ℕ} (M : Fin n → Matrix Bool Bool ℂ) :
    QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (Matrix.multilinearContract M ψ.ofLp)
  map_add' ψ φ := by ext x; exact congr_fun (Matrix.multilinearContract_add M ψ.ofLp φ.ofLp) x
  map_smul' c ψ := by ext x; exact congr_fun (Matrix.multilinearContract_smul M c ψ.ofLp) x

theorem kronProdOp_def {n : ℕ} (M : Fin n → Matrix Bool Bool ℂ) (ψ : QubitSpace n) :
    kronProdOp M ψ = WithLp.toLp 2 (Matrix.multilinearContract M ψ.ofLp) := by
  rw [kronProdOp]; rfl
@[simp, grind =] theorem kronProdOp_apply {n : ℕ} (M : Fin n → Matrix Bool Bool ℂ)
    (ψ : QubitSpace n) (x : Fin n → Bool) : (kronProdOp M ψ).ofLp x =
      ∑ θ : Fin n → Bool, (∏ i : Fin n, M i (x i) (θ i)) * ψ.ofLp θ := by
  rw [kronProdOp_def, WithLp.ofLp_toLp, Matrix.multilinearContract_apply]
@[simp] theorem kronProdOp_pureQubitState {n : ℕ} (M : Fin n → Matrix Bool Bool ℂ)
    (v : Fin n → Bool → ℂ) :
    kronProdOp M (pureQubitState v) = pureQubitState (fun i ↦ M i *ᵥ v i) := by
  ext x; rw [kronProdOp_apply, pureQubitState_apply, ← Matrix.outerProd_apply]
  simpa [Matrix.multilinearContract_apply, pureQubitState_apply, Matrix.outerProd_apply] using
    congr_fun (Matrix.multilinearContract_outerProd M v) x

/-- Sum of $R_u$ Kronecker-product operators $\sum_{r=1}^{R_u} \bigotimes_{i=1}^n A_r^{(i)}$. -/
noncomputable def kronOpEval {n R_u : ℕ} (A : Fin R_u → Fin n → Matrix Bool Bool ℂ) :
    QubitSpace n →ₗ[ℂ] QubitSpace n := ∑ r : Fin R_u, kronProdOp (A r)
theorem kronOpEval_def {n R_u : ℕ} (A : Fin R_u → Fin n → Matrix Bool Bool ℂ) :
    kronOpEval A = ∑ r : Fin R_u, kronProdOp (A r) := by rw [kronOpEval]
@[simp, grind =] theorem kronOpEval_apply {n R_u : ℕ} (A : Fin R_u → Fin n → Matrix Bool Bool ℂ)
    (ψ : QubitSpace n) (x : Fin n → Bool) : (kronOpEval A ψ).ofLp x =
      ∑ r : Fin R_u, ∑ θ : Fin n → Bool, (∏ i : Fin n, A r i (x i) (θ i)) * ψ.ofLp θ := by
  simp [kronOpEval_def, LinearMap.sum_apply]

/-- Action of `kronOpEval A` on a pure product state `pureQubitState v`. -/
theorem kronOpEval_pureQubitState {n R_u : ℕ} (A : Fin R_u → Fin n → Matrix Bool Bool ℂ)
    (v : Fin n → Bool → ℂ) :
    kronOpEval A (pureQubitState v) = ∑ r : Fin R_u, pureQubitState (fun i ↦ A r i *ᵥ v i) := by
  simp [kronOpEval_def, LinearMap.sum_apply]

/-- Applying an $R_u$-term Kronecker-sum operator multiplies `cpRank` by at most $R_u$. -/
theorem cpRank_kronOpEval_le {n R_u : ℕ} [NeZero n]
    (A : Fin R_u → Fin n → Matrix Bool Bool ℂ) (ψ : QubitSpace n) :
    cpRank (kronOpEval A ψ) ≤ R_u * cpRank ψ := by
  obtain ⟨B, hB⟩ := hasCPRankAtMost_iff.mp (cpRank_le_iff.mp (le_refl (cpRank ψ)))
  have hterm : ∀ r : Fin R_u, cpRank (kronProdOp (A r) ψ) ≤ cpRank ψ := fun r ↦ by
    conv_lhs => rw [← hB, cpEval_def, map_sum]
    simp_rw [kronProdOp_pureQubitState]
    exact (cpRank_sum_le _ _).trans
      ((Finset.sum_le_sum fun _ _ ↦ cpRank_pureQubitState_le_one _).trans (by simp))
  rw [kronOpEval_def, LinearMap.sum_apply]
  exact (cpRank_sum_le _ _).trans ((Finset.sum_le_sum fun r _ ↦ hterm r).trans (by simp))

/-! ### 2. Euclidean matrix operators, outer products, and tensor-product operators -/

/-- Linear operator on `EuclideanSpace ℂ ι` induced by left matrix multiplication `M *ᵥ ·`. -/
noncomputable def euclidMatrixOp {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) :
    EuclideanSpace ℂ ι →ₗ[ℂ] EuclideanSpace ℂ ι where
  toFun ψ := WithLp.toLp 2 (M *ᵥ ψ.ofLp)
  map_add' _ _ := by ext i; simp [Matrix.mulVec_add]
  map_smul' _ _ := by ext i; simp [Matrix.mulVec_smul]

@[simp, grind =] theorem euclidMatrixOp_apply {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ)
    (ψ : EuclideanSpace ℂ ι) (i : ι) :
    (euclidMatrixOp M ψ).ofLp i = ∑ j : ι, M i j * ψ.ofLp j := by
  rw [euclidMatrixOp, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct]
@[simp] theorem euclidMatrixOp_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    euclidMatrixOp (1 : Matrix ι ι ℂ) = LinearMap.id := by ext ψ i; simp [Matrix.one_apply]
theorem euclidMatrixOp_mul {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    euclidMatrixOp (A * B) = (euclidMatrixOp A).comp (euclidMatrixOp B) := by
  ext ψ i; simp only [euclidMatrixOp_apply, LinearMap.comp_apply, Matrix.mul_apply, Finset.sum_mul,
    Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
theorem euclidMatrixOp_add {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ) :
    euclidMatrixOp (A + B) = euclidMatrixOp A + euclidMatrixOp B := by
  ext ψ i; simp [add_mul, Finset.sum_add_distrib]
theorem inner_euclidMatrixOp_left {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ)
    (ψ φ : EuclideanSpace ℂ ι) : ⟪euclidMatrixOp M ψ, φ⟫_ℂ = ⟪ψ, euclidMatrixOp Mᴴ φ⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, euclidMatrixOp_apply, Matrix.conjTranspose_apply,
    Complex.star_def, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Unitary `LinearIsometryEquiv` induced by a matrix `M` satisfying `Mᴴ * M = 1`. -/
noncomputable def euclidMatrixUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (hM : Mᴴ * M = 1) : EuclideanSpace ℂ ι ≃ₗᵢ[ℂ] EuclideanSpace ℂ ι :=
  LinearEquiv.isometryOfInner
    (LinearEquiv.ofLinearMap (euclidMatrixOp M) (euclidMatrixOp Mᴴ)
      (by rw [← euclidMatrixOp_mul, mul_eq_one_comm.mpr hM, euclidMatrixOp_one])
      (by rw [← euclidMatrixOp_mul, hM, euclidMatrixOp_one]))
    fun ψ φ ↦ by
      change ⟪euclidMatrixOp M ψ, euclidMatrixOp M φ⟫_ℂ = ⟪ψ, φ⟫_ℂ
      rw [inner_euclidMatrixOp_left, ← LinearMap.comp_apply, ← euclidMatrixOp_mul, hM,
        euclidMatrixOp_one, LinearMap.id_apply]
@[simp] theorem euclidMatrixUnitary_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℂ) (hM : Mᴴ * M = 1) (ψ : EuclideanSpace ℂ ι) :
    euclidMatrixUnitary M hM ψ = euclidMatrixOp M ψ := by rw [euclidMatrixUnitary]; rfl

/-- Tensor product vector $|u\rangle \otimes |v\rangle$ in `EuclideanSpace ℂ (V × W)`. -/
noncomputable def prodKet {V W : Type*} (u : EuclideanSpace ℂ V) (v : EuclideanSpace ℂ W) :
    EuclideanSpace ℂ (V × W) := WithLp.toLp 2 fun e ↦ u.ofLp e.1 * v.ofLp e.2
@[simp, grind =] theorem prodKet_apply {V W : Type*} (u : EuclideanSpace ℂ V)
    (v : EuclideanSpace ℂ W) (x : V) (y : W) : (prodKet u v).ofLp (x, y) = u.ofLp x * v.ofLp y := by
  rw [prodKet, WithLp.ofLp_toLp]
@[simp] theorem inner_prodKet {V W : Type*} [Fintype V] [Fintype W]
    (u₁ u₂ : EuclideanSpace ℂ V) (v₁ v₂ : EuclideanSpace ℂ W) :
    ⟪prodKet u₁ v₁, prodKet u₂ v₂⟫_ℂ = ⟪u₁, u₂⟫_ℂ * ⟪v₁, v₂⟫_ℂ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, prodKet_apply, Fintype.sum_prod_type, map_mul]
  refine (Finset.sum_congr rfl fun _ _ ↦ ?_).trans (Finset.sum_mul _ _ _).symm
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp] theorem prodKet_single_one {V W : Type*} [DecidableEq V] [DecidableEq W] (x : V) (y : W) :
    prodKet (EuclideanSpace.single x (1 : ℂ)) (EuclideanSpace.single y (1 : ℂ)) =
      EuclideanSpace.single (x, y) (1 : ℂ) := by
  ext ⟨a, b⟩; simp only [prodKet_apply, PiLp.ofLp_single, Pi.single_apply, Prod.ext_iff]
  by_cases h1 : a = x <;> by_cases h2 : b = y <;> simp [h1, h2]

/-- Rank-1 outer-product operator $|u\rangle\langle v|$ on a complex inner product space. -/
noncomputable def ketBra {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u v : H) : H →ₗ[ℂ] H where
  toFun ψ := ⟪v, ψ⟫_ℂ • u
  map_add' _ _ := by rw [inner_add_right, add_smul]
  map_smul' _ _ := by simp [inner_smul_right, smul_smul]
@[simp, grind =] theorem ketBra_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u v ψ : H) : ketBra u v ψ = ⟪v, ψ⟫_ℂ • u := by rw [ketBra]; rfl
theorem ketBra_comp_ketBra {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u v w z : H) : (ketBra u v).comp (ketBra w z) = ⟪v, w⟫_ℂ • ketBra u z := by
  ext ψ; simp [smul_smul, mul_comm]
theorem inner_ketBra_self_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u ψ φ : H) : ⟪ketBra u u ψ, φ⟫_ℂ = ⟪ψ, ketBra u u φ⟫_ℂ := by
  simp only [ketBra_apply, inner_smul_left, inner_smul_right, inner_conj_symm, mul_comm]
theorem sum_ketBra_single {V : Type*} [Fintype V] [DecidableEq V] :
    (∑ x : V, ketBra (EuclideanSpace.single x (1 : ℂ)) (EuclideanSpace.single x (1 : ℂ))) =
      LinearMap.id := by
  refine LinearMap.ext fun ψ ↦ ?_; ext y
  simp only [LinearMap.sum_apply, LinearMap.id_apply, WithLp.ofLp_sum, Finset.sum_apply,
    ketBra_apply, PiLp.smul_apply, smul_eq_mul, PiLp.ofLp_single, Pi.single_apply,
    EuclideanSpace.inner_single_left, map_one, one_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

/-- Tensor product $A \otimes B$ of linear operators on `EuclideanSpace ℂ V` and `W`. -/
noncomputable def edgeProdOp {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (A : EuclideanSpace ℂ V →ₗ[ℂ] EuclideanSpace ℂ V)
    (B : EuclideanSpace ℂ W →ₗ[ℂ] EuclideanSpace ℂ W) :
    EuclideanSpace ℂ (V × W) →ₗ[ℂ] EuclideanSpace ℂ (V × W) where
  toFun ψ := WithLp.toLp 2 fun e ↦ ∑ x : V, ∑ y : W,
    (A (EuclideanSpace.single x 1)).ofLp e.1 * (B (EuclideanSpace.single y 1)).ofLp e.2 *
      ψ.ofLp (x, y)
  map_add' _ _ := by ext ⟨_, _⟩; simp only [PiLp.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' _ _ := by
    ext ⟨_, _⟩; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
@[simp, grind =] theorem edgeProdOp_apply {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (A : EuclideanSpace ℂ V →ₗ[ℂ] EuclideanSpace ℂ V)
    (B : EuclideanSpace ℂ W →ₗ[ℂ] EuclideanSpace ℂ W)
    (ψ : EuclideanSpace ℂ (V × W)) (x' : V) (y' : W) : (edgeProdOp A B ψ).ofLp (x', y') =
      ∑ x : V, ∑ y : W, (A (EuclideanSpace.single x 1)).ofLp x' *
        (B (EuclideanSpace.single y 1)).ofLp y' * ψ.ofLp (x, y) := by rw [edgeProdOp]; rfl

theorem edgeProdOp_ketBra {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (u₁ v₁ : EuclideanSpace ℂ V) (u₂ v₂ : EuclideanSpace ℂ W) :
    edgeProdOp (ketBra u₁ v₁) (ketBra u₂ v₂) = ketBra (prodKet u₁ u₂) (prodKet v₁ v₂) := by
  refine LinearMap.ext fun ψ ↦ ?_; ext ⟨x', y'⟩; rw [edgeProdOp_apply]
  simp_rw [ketBra_apply, EuclideanSpace.inner_single_right, one_mul, PiLp.smul_apply, smul_eq_mul]
  simp only [prodKet_apply, PiLp.inner_apply, RCLike.inner_apply, Fintype.sum_prod_type, map_mul]
  refine (Finset.sum_congr rfl fun _ _ ↦ ?_).trans (Finset.sum_mul _ _ _).symm
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem edgeProdOp_sum_left {ι V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (s : Finset ι)
    (A : ι → EuclideanSpace ℂ V →ₗ[ℂ] EuclideanSpace ℂ V)
    (B : EuclideanSpace ℂ W →ₗ[ℂ] EuclideanSpace ℂ W) :
    edgeProdOp (∑ i ∈ s, A i) B = ∑ i ∈ s, edgeProdOp (A i) B := by
  refine LinearMap.ext fun ψ ↦ ?_; ext ⟨_, _⟩
  simp only [edgeProdOp_apply, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    Finset.sum_mul]
  exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

theorem edgeProdOp_sub_right {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (A : EuclideanSpace ℂ V →ₗ[ℂ] EuclideanSpace ℂ V)
    (B₁ B₂ : EuclideanSpace ℂ W →ₗ[ℂ] EuclideanSpace ℂ W) :
    edgeProdOp A (B₁ - B₂) = edgeProdOp A B₁ - edgeProdOp A B₂ := by
  refine LinearMap.ext fun ψ ↦ ?_; ext ⟨_, _⟩
  simp only [edgeProdOp_apply, LinearMap.sub_apply, PiLp.sub_apply, mul_sub, sub_mul,
    Finset.sum_sub_distrib]

theorem edgeProdOp_smul_right {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (A : EuclideanSpace ℂ V →ₗ[ℂ] EuclideanSpace ℂ V) (c : ℂ)
    (B : EuclideanSpace ℂ W →ₗ[ℂ] EuclideanSpace ℂ W) :
    edgeProdOp A (c • B) = c • edgeProdOp A B := by
  refine LinearMap.ext fun ψ ↦ ?_; ext ⟨_, _⟩
  simp only [edgeProdOp_apply, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

theorem euclidMatrixOp_kronecker {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (A : Matrix V V ℂ) (B : Matrix W W ℂ) :
    euclidMatrixOp (A ⊗ₖ B) = edgeProdOp (euclidMatrixOp A) (euclidMatrixOp B) := by
  refine LinearMap.ext fun ψ ↦ ?_; ext ⟨_, _⟩
  simp only [euclidMatrixOp_apply, edgeProdOp_apply, Matrix.kronecker_apply,
    Fintype.sum_prod_type, PiLp.ofLp_single, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-! ### 3. Coined 1D quantum walk (`qwalk.tex` eqs. 7.1–7.2) -/

/-- Cyclic left-shift permutation matrix $L \in \mathbb{C}^{N \times N}$ via `Matrix.circulant`. -/
def leftShiftMat (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.circulant fun k ↦ if k.1 = 1 % N then 1 else 0
theorem leftShiftMat_def (N : ℕ) :
    leftShiftMat N = Matrix.circulant fun k ↦ if k.1 = 1 % N then 1 else 0 := by rw [leftShiftMat]

/-- Cyclic right-shift permutation matrix $R \in \mathbb{C}^{N \times N}$ via `Matrix.circulant`. -/
def rightShiftMat (N : ℕ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.circulant fun k ↦ if k.1 = (N - 1) % N then 1 else 0
theorem rightShiftMat_def (N : ℕ) :
    rightShiftMat N = Matrix.circulant fun k ↦ if k.1 = (N - 1) % N then 1 else 0 := by
  rw [rightShiftMat]

@[simp, grind =] theorem leftShiftMat_apply (N : ℕ) (i j : Fin N) :
    leftShiftMat N i j = if i.1 = (j.1 + 1) % N then 1 else 0 := by
  rw [leftShiftMat_def, Matrix.circulant_apply]
  have hiff : (i - j).1 = 1 % N ↔ i.1 = (j.1 + 1) % N := by
    rw [Fin.sub_def]; dsimp only; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h1 : (N - j.1 + i.1 + j.1) % N = (1 + j.1) % N := by
        rw [Nat.add_mod, h, ← Nat.add_mod]
      rwa [show N - j.1 + i.1 + j.1 = i.1 + N by have := j.2; omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt i.2, add_comm 1 j.1] at h1
    · rw [h, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show N - j.1 + (j.1 + 1) = 1 + N by have := j.2; omega, Nat.add_mod_right]
  simp [hiff]
theorem leftShiftMat_eq_one_iff (N : ℕ) (i j : Fin N) :
    leftShiftMat N i j = 1 ↔ i.1 = (j.1 + 1) % N := by simp [leftShiftMat_apply]

@[simp] theorem conjTranspose_leftShiftMat (N : ℕ) : (leftShiftMat N)ᴴ = rightShiftMat N := by
  rw [leftShiftMat_def, rightShiftMat_def, Matrix.Fin.conjTranspose_circulant]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · ext i; exact i.elim0
  · refine congr_arg Matrix.circulant (funext fun k ↦ ?_)
    have hiff : (-k).1 = 1 % N ↔ k.1 = (N - 1) % N := by
      have hk : (-k).1 = (N - k.1) % N := by rw [Fin.neg_def]
      rw [hk]; rcases eq_or_lt_of_le (Nat.succ_le_of_lt hN) with hN1 | hN2
      · simp [← hN1, show k.1 = 0 by have := k.2; omega]
      · rw [Nat.mod_eq_of_lt hN2, Nat.mod_eq_of_lt (show N - 1 < N by omega)]
        rcases Nat.eq_zero_or_pos k.1 with hk0 | hkpos
        · rw [hk0, Nat.sub_zero, Nat.mod_self]; omega
        · rw [Nat.mod_eq_of_lt (show N - k.1 < N by omega)]; have := k.2; omega
    simp only [Pi.star_apply]
    by_cases h : (-k).1 = 1 % N
    · rw [ite_eq_left_iff.mpr fun hc ↦ (hc h).elim,
        ite_eq_left_iff.mpr fun hc ↦ (hc (hiff.mp h)).elim, star_one]
    · rw [ite_eq_right_iff.mpr fun hc ↦ (h hc).elim,
        ite_eq_right_iff.mpr fun hc ↦ (h (hiff.mpr hc)).elim, star_zero]

@[simp] theorem conjTranspose_rightShiftMat (N : ℕ) : (rightShiftMat N)ᴴ = leftShiftMat N := by
  rw [← conjTranspose_leftShiftMat, Matrix.conjTranspose_conjTranspose]
@[simp, grind =] theorem rightShiftMat_apply (N : ℕ) (i j : Fin N) :
    rightShiftMat N i j = if j.1 = (i.1 + 1) % N then 1 else 0 := by
  rw [← conjTranspose_leftShiftMat, Matrix.conjTranspose_apply, leftShiftMat_apply]
  split_ifs <;> simp
theorem rightShiftMat_eq_one_iff (N : ℕ) (i j : Fin N) :
    rightShiftMat N i j = 1 ↔ j.1 = (i.1 + 1) % N := by simp [rightShiftMat_apply]

@[simp] theorem leftShiftMat_mul_rightShiftMat (N : ℕ) :
    leftShiftMat N * rightShiftMat N = 1 := by
  ext i k; have hN : 0 < N := Fin.pos i
  let j₀ : Fin N := ⟨(i.1 + (N - 1)) % N, Nat.mod_lt _ hN⟩
  have hj₀ : i.1 = (j₀.1 + 1) % N := by
    dsimp [j₀]; rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show i.1 + (N - 1) + 1 = i.1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
  have huniq : ∀ j : Fin N, i.1 = (j.1 + 1) % N → j = j₀ := fun j hj ↦ Fin.ext <| by
    dsimp [j₀]
    have hadd : (j.1 + 1 + (N - 1)) % N = (i.1 + (N - 1)) % N :=
      (Nat.add_mod _ _ _).trans ((congr_arg (fun t ↦ (t + (N - 1) % N) % N) hj.symm).trans
        ((congr_arg (fun t ↦ (t + (N - 1) % N) % N) (Nat.mod_eq_of_lt i.2).symm).trans
          (Nat.add_mod _ _ _).symm))
    rwa [show j.1 + 1 + (N - 1) = j.1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt j.2] at hadd
  rw [Matrix.mul_apply, Finset.sum_eq_single j₀]
  · rw [leftShiftMat_apply, rightShiftMat_apply, ite_eq_left_iff.mpr fun h ↦ (h hj₀).elim,
      one_mul, ← hj₀]; simp [Matrix.one_apply, Fin.ext_iff, eq_comm]
  · intro j _ hjne
    rw [leftShiftMat_apply, ite_eq_right_iff.mpr fun h ↦ (hjne (huniq j h)).elim, zero_mul]
  · intro h; exact False.elim (h (Finset.mem_univ j₀))

@[simp] theorem rightShiftMat_mul_leftShiftMat (N : ℕ) : rightShiftMat N * leftShiftMat N = 1 :=
  mul_eq_one_comm.mpr (leftShiftMat_mul_rightShiftMat N)
theorem conjTranspose_leftShiftMat_mul_self (N : ℕ) :
    (leftShiftMat N)ᴴ * leftShiftMat N = 1 := by
  rw [conjTranspose_leftShiftMat, rightShiftMat_mul_leftShiftMat]
theorem conjTranspose_rightShiftMat_mul_self (N : ℕ) :
    (rightShiftMat N)ᴴ * rightShiftMat N = 1 := by
  rw [conjTranspose_rightShiftMat, leftShiftMat_mul_rightShiftMat]

private lemma conjTranspose_projBitMat (b : Bool) : (projBitMat b)ᴴ = projBitMat b := by
  ext b₁ b₂; cases b <;> cases b₁ <;> cases b₂ <;> simp

/-- Matrix of the coined 1D quantum walk $(I \otimes H)(L \otimes E_1 + R \otimes E_2)$ on
`Fin N × Bool`. -/
noncomputable def coinedWalk1DMat (N : ℕ) : Matrix (Fin N × Bool) (Fin N × Bool) ℂ :=
  ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ hadamardMat) *
    (leftShiftMat N ⊗ₖ projZeroMat + rightShiftMat N ⊗ₖ projOneMat)
theorem coinedWalk1DMat_def (N : ℕ) : coinedWalk1DMat N =
    ((1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ hadamardMat) *
      (leftShiftMat N ⊗ₖ projZeroMat + rightShiftMat N ⊗ₖ projOneMat) := by rw [coinedWalk1DMat]

/-- Unitarity $U^{\mathrm{H}} U = I$ of `coinedWalk1DMat N`. -/
theorem conjTranspose_coinedWalk1DMat_mul_self (N : ℕ) :
    (coinedWalk1DMat N)ᴴ * coinedWalk1DMat N = 1 := by
  let C : Matrix (Fin N × Bool) (Fin N × Bool) ℂ := (1 : Matrix (Fin N) (Fin N) ℂ) ⊗ₖ hadamardMat
  let S : Matrix (Fin N × Bool) (Fin N × Bool) ℂ :=
    leftShiftMat N ⊗ₖ projZeroMat + rightShiftMat N ⊗ₖ projOneMat
  have hC : Cᴴ * C = 1 := by
    dsimp [C]; rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_one, Matrix.mul_one, conjTranspose_hadamardMat_mul_self,
      Matrix.one_kronecker_one]
  have hS : Sᴴ * S = 1 := by
    dsimp [S]
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
      conjTranspose_projBitMat, conjTranspose_projBitMat, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      conjTranspose_leftShiftMat_mul_self, conjTranspose_rightShiftMat_mul_self,
      projBitMat_mul_self, projBitMat_mul_self, projBitMat_mul_of_ne (by decide : false ≠ true),
      projBitMat_mul_of_ne (by decide : true ≠ false), Matrix.kronecker_zero, Matrix.kronecker_zero,
      add_zero, zero_add, ← Matrix.kronecker_add, projZeroMat_add_projOneMat,
      Matrix.one_kronecker_one]
  rw [coinedWalk1DMat_def]; change (C * S)ᴴ * (C * S) = 1
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Cᴴ, hC, Matrix.one_mul, hS]

theorem coinedWalk1DMat_mul_conjTranspose_self (N : ℕ) :
    coinedWalk1DMat N * (coinedWalk1DMat N)ᴴ = 1 :=
  mul_eq_one_comm.mpr (conjTranspose_coinedWalk1DMat_mul_self N)

/-- Unitary coined 1D quantum walk operator $U = (I \otimes H)(L \otimes E_1 + R \otimes E_2)$. -/
noncomputable def coinedWalk1D (N : ℕ) :
    EuclideanSpace ℂ (Fin N × Bool) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin N × Bool) :=
  euclidMatrixUnitary (coinedWalk1DMat N) (conjTranspose_coinedWalk1DMat_mul_self N)

/-- Tensor-product factorization of `coinedWalk1D N` as $(I \otimes H)(L \otimes E_1 + R \otimes
E_2)$. -/
theorem coinedWalk1D_toLinearMap (N : ℕ) :
    (coinedWalk1D N).toLinearMap =
      (edgeProdOp LinearMap.id (euclidMatrixOp hadamardMat)).comp
        (edgeProdOp (euclidMatrixOp (leftShiftMat N)) (euclidMatrixOp projZeroMat) +
          edgeProdOp (euclidMatrixOp (rightShiftMat N)) (euclidMatrixOp projOneMat)) := by
  refine LinearMap.ext fun ψ ↦ ?_; ext e; change (coinedWalk1D N ψ).ofLp e = _
  rw [coinedWalk1D, euclidMatrixUnitary_apply, coinedWalk1DMat_def, euclidMatrixOp_mul,
    euclidMatrixOp_add, euclidMatrixOp_kronecker, euclidMatrixOp_kronecker,
    euclidMatrixOp_kronecker, euclidMatrixOp_one]

/-- Equivalence identifying `(n + 1)`-qubit bitstrings with `Fin (2 ^ n) × Bool`. -/
noncomputable def posCoinFinEquiv (n : ℕ) : (Fin (n + 1) → Bool) ≃ Fin (2 ^ n) × Bool where
  toFun x := (bitVecEquivFin n (x ∘ Fin.castSucc), x (Fin.last n))
  invFun p := Fin.lastCases p.2 ((bitVecEquivFin n).symm p.1)
  left_inv x := funext fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp [Function.comp_def]) i
  right_inv p := by ext <;> simp [Function.comp_def]

/-- Unitary equivalence between `QubitSpace (n + 1)` and `EuclideanSpace ℂ (Fin (2 ^ n) × Bool)`. -/
noncomputable def qubitSuccEquivPosCoin (n : ℕ) :
    QubitSpace (n + 1) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (2 ^ n) × Bool) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (posCoinFinEquiv n)

/-! ### 4. General Szegedy quantum walk (`qwalk.tex` eqs. 7.3–7.9) -/

/-- Bipartite edge Hilbert space $\mathcal{H}^{|V|^2} = \ell^2(V \times V, \mathbb{C})$. -/
abbrev EdgeSpace (V : Type*) : Type _ := EuclideanSpace ℂ (V × V)

/-- Computational basis ket $|x, y\rangle \in \mathrm{EdgeSpace}\,V$. -/
noncomputable def edgeKet {V : Type*} [DecidableEq V] (x y : V) : EdgeSpace V :=
  EuclideanSpace.single (x, y) 1
theorem edgeKet_def {V : Type*} [DecidableEq V] (x y : V) :
    edgeKet x y = EuclideanSpace.single (x, y) 1 := by rw [edgeKet]
@[simp, grind =] theorem edgeKet_apply {V : Type*} [DecidableEq V] (x y a b : V) :
    (edgeKet x y).ofLp (a, b) = if (a, b) = (x, y) then 1 else 0 := by simp [edgeKet_def]
theorem edgeKet_eq_prodKet {V : Type*} [DecidableEq V] (x y : V) :
    edgeKet x y = prodKet (EuclideanSpace.single x 1) (EuclideanSpace.single y 1) := by
  rw [edgeKet_def, prodKet_single_one]
@[simp] theorem inner_edgeKet {V : Type*} [Fintype V] [DecidableEq V] (x₁ y₁ x₂ y₂ : V) :
    ⟪edgeKet x₁ y₁, edgeKet x₂ y₂⟫_ℂ = if (x₁, y₁) = (x₂, y₂) then 1 else 0 := by
  rw [edgeKet_def, edgeKet_def, EuclideanSpace.inner_single_left, map_one, one_mul,
    PiLp.ofLp_single, Pi.single_apply, eq_comm]

/-- Neighbor superposition $|\phi^{(x)}\rangle = \sum_{y \in V} \sqrt{P_{yx}} |y\rangle$. -/
noncomputable def szegedyPhi {V : Type*} (P : Matrix V V ℝ) (x : V) : EuclideanSpace ℂ V :=
  WithLp.toLp 2 fun y ↦ (Real.sqrt (P y x) : ℂ)
theorem szegedyPhi_def {V : Type*} (P : Matrix V V ℝ) (x : V) :
    szegedyPhi P x = WithLp.toLp 2 fun y ↦ (Real.sqrt (P y x) : ℂ) := by rw [szegedyPhi]
@[simp, grind =] theorem szegedyPhi_apply {V : Type*} (P : Matrix V V ℝ) (x y : V) :
    (szegedyPhi P x).ofLp y = (Real.sqrt (P y x) : ℂ) := by rw [szegedyPhi_def, WithLp.ofLp_toLp]
theorem szegedyPhi_eq_sum {V : Type*} [Fintype V] [DecidableEq V] (P : Matrix V V ℝ) (x : V) :
    szegedyPhi P x = ∑ y : V, (Real.sqrt (P y x) : ℂ) • EuclideanSpace.single y 1 := by
  ext z; simp [WithLp.ofLp_sum, PiLp.ofLp_single, Pi.single_apply]

theorem inner_szegedyPhi_self {V : Type*} [Fintype V] {P : Matrix V V ℝ} (x : V)
    (hnn : ∀ y, 0 ≤ P y x) :
    ⟪szegedyPhi P x, szegedyPhi P x⟫_ℂ = ((∑ y : V, P y x : ℝ) : ℂ) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, szegedyPhi_apply, Complex.conj_ofReal]
  push_cast; exact Finset.sum_congr rfl fun y _ ↦ by exact_mod_cast Real.mul_self_sqrt (hnn y)

theorem isNormalizedState_szegedyPhi {V : Type*} [Fintype V] {P : Matrix V V ℝ}
    (hP : Matrix.IsColStochastic P) (x : V) : IsNormalizedState (szegedyPhi P x) := by
  rw [isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ),
    inner_szegedyPhi_self x (fun y ↦ hP.nonneg y x), hP.sum_col x, Complex.ofReal_one]

/-- Edge superposition state $|\psi^{(x)}\rangle = |x\rangle \otimes |\phi^{(x)}\rangle$. -/
noncomputable def szegedyEdgeState {V : Type*} [DecidableEq V] (P : Matrix V V ℝ) (x : V) :
    EdgeSpace V := prodKet (EuclideanSpace.single x 1) (szegedyPhi P x)
theorem szegedyEdgeState_def {V : Type*} [DecidableEq V] (P : Matrix V V ℝ) (x : V) :
    szegedyEdgeState P x = prodKet (EuclideanSpace.single x 1) (szegedyPhi P x) := by
  rw [szegedyEdgeState]
@[simp, grind =] theorem szegedyEdgeState_apply {V : Type*} [DecidableEq V] (P : Matrix V V ℝ)
    (x a b : V) :
    (szegedyEdgeState P x).ofLp (a, b) = if a = x then (Real.sqrt (P b x) : ℂ) else 0 := by
  rw [szegedyEdgeState_def, prodKet_apply, PiLp.ofLp_single, Pi.single_apply, szegedyPhi_apply]
  split_ifs <;> simp
theorem szegedyEdgeState_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (x : V) :
    szegedyEdgeState P x = ∑ y : V, (Real.sqrt (P y x) : ℂ) • edgeKet x y := by
  ext ⟨a, b⟩; simp [WithLp.ofLp_sum, Prod.ext_iff]
  split_ifs with h <;> simp [h]

theorem inner_szegedyEdgeState {V : Type*} [Fintype V] [DecidableEq V] {P : Matrix V V ℝ}
    (hP : Matrix.IsColStochastic P) (x₁ x₂ : V) :
    ⟪szegedyEdgeState P x₁, szegedyEdgeState P x₂⟫_ℂ = if x₁ = x₂ then 1 else 0 := by
  rw [szegedyEdgeState_def, szegedyEdgeState_def, inner_prodKet, EuclideanSpace.inner_single_left,
    map_one, one_mul, PiLp.ofLp_single, Pi.single_apply]
  by_cases h : x₁ = x₂
  · subst h; simp only [↓reduceIte, one_mul]
    exact (isNormalizedState_szegedyPhi hP x₁).inner_self_eq_one
  · simp [h]

theorem isNormalizedState_szegedyEdgeState {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : Matrix.IsColStochastic P) (x : V) :
    IsNormalizedState (szegedyEdgeState P x) := by
  rw [isNormalizedState_iff_inner_self_eq_one (𝕜 := ℂ), inner_szegedyEdgeState hP,
    ite_eq_left_iff.mpr fun hc ↦ (hc rfl).elim]

/-- Bipartite SWAP operator $S = \sum_{x, y} |y, x\rangle\langle x, y|$ on `EdgeSpace V`. -/
noncomputable def szegedySwap {V : Type*} [Fintype V] : EdgeSpace V ≃ₗᵢ[ℂ] EdgeSpace V :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.prodComm V V)
@[simp, grind =] theorem szegedySwap_apply {V : Type*} [Fintype V] (ψ : EdgeSpace V) (x y : V) :
    (szegedySwap ψ).ofLp (x, y) = ψ.ofLp (y, x) := by rw [szegedySwap]; rfl
@[simp] theorem szegedySwap_symm {V : Type*} [Fintype V] :
    (szegedySwap : EdgeSpace V ≃ₗᵢ[ℂ] EdgeSpace V).symm = szegedySwap := by
  ext ψ ⟨x, y⟩; simp [szegedySwap, LinearIsometryEquiv.piLpCongrLeft_symm]
@[simp] theorem szegedySwap_edgeKet {V : Type*} [Fintype V] [DecidableEq V] (x y : V) :
    szegedySwap (edgeKet x y) = edgeKet y x := by ext ⟨a, b⟩; simp [Prod.ext_iff, and_comm]
@[simp] theorem szegedySwap_prodKet {V : Type*} [Fintype V] (u v : EuclideanSpace ℂ V) :
    szegedySwap (prodKet u v) = prodKet v u := by ext ⟨x, y⟩; simp [mul_comm]

theorem szegedySwap_eq_sum_ketBra {V : Type*} [Fintype V] [DecidableEq V] :
    (szegedySwap : EdgeSpace V ≃ₗᵢ[ℂ] EdgeSpace V).toLinearMap =
      ∑ x : V, ∑ y : V, ketBra (edgeKet y x) (edgeKet x y) := by
  refine LinearMap.ext fun ψ ↦ ?_; ext ⟨a, b⟩; change (szegedySwap ψ).ofLp (a, b) = _
  simp only [szegedySwap_apply, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    ketBra_apply, PiLp.smul_apply, smul_eq_mul, edgeKet_def, EuclideanSpace.inner_single_left,
    map_one, one_mul, PiLp.ofLp_single, Pi.single_apply, Prod.ext_iff]
  rw [Finset.sum_eq_single b (fun _ _ hx ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hx])
    (fun h ↦ False.elim (h (Finset.mem_univ b))),
    Finset.sum_eq_single a (fun _ _ hy ↦ by simp [Ne.symm hy])
    (fun h ↦ False.elim (h (Finset.mem_univ a)))]; simp

/-- Szegedy diffusion operator $U^{(d)} = 2 \sum_{x \in V} |\psi^{(x)}\rangle\langle\psi^{(x)}| -
I$ on `EdgeSpace V`. -/
noncomputable def szegedyDiffuser {V : Type*} [Fintype V] [DecidableEq V] (P : Matrix V V ℝ) :
    EdgeSpace V →ₗ[ℂ] EdgeSpace V :=
  (2 : ℂ) • (∑ x : V, ketBra (szegedyEdgeState P x) (szegedyEdgeState P x)) - LinearMap.id
theorem szegedyDiffuser_def {V : Type*} [Fintype V] [DecidableEq V] (P : Matrix V V ℝ) :
    szegedyDiffuser P =
      (2 : ℂ) • (∑ x : V, ketBra (szegedyEdgeState P x) (szegedyEdgeState P x)) - LinearMap.id := by
  rw [szegedyDiffuser]

/-- Fiberwise tensor-product form of `szegedyDiffuser`:
$\sum_{x \in V} |x\rangle\langle x| \otimes (2|\phi^{(x)}\rangle\langle\phi^{(x)}| - I)$. -/
theorem szegedyDiffuser_eq_sum_prodOp {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) : szegedyDiffuser P = ∑ x : V, edgeProdOp
      (ketBra (EuclideanSpace.single x (1 : ℂ)) (EuclideanSpace.single x (1 : ℂ)))
      ((2 : ℂ) • ketBra (szegedyPhi P x) (szegedyPhi P x) - LinearMap.id) := by
  have hid : (∑ x : V, edgeProdOp
      (ketBra (EuclideanSpace.single x (1 : ℂ)) (EuclideanSpace.single x (1 : ℂ)))
      (LinearMap.id : EuclideanSpace ℂ V →ₗ[ℂ] EuclideanSpace ℂ V)) = LinearMap.id := by
    rw [← edgeProdOp_sum_left, sum_ketBra_single, ← euclidMatrixOp_one (ι := V),
      ← euclidMatrixOp_kronecker, Matrix.one_kronecker_one, euclidMatrixOp_one]
  rw [szegedyDiffuser_def]
  simp_rw [edgeProdOp_sub_right, edgeProdOp_smul_right, edgeProdOp_ketBra, ← szegedyEdgeState_def]
  rw [Finset.sum_sub_distrib, ← Finset.smul_sum, hid]

theorem szegedyDiffuser_comp_self {V : Type*} [Fintype V] [DecidableEq V] {P : Matrix V V ℝ}
    (hP : Matrix.IsColStochastic P) :
    (szegedyDiffuser P).comp (szegedyDiffuser P) = LinearMap.id := by
  refine LinearMap.ext fun ψ ↦ ?_
  let Q : EdgeSpace V →ₗ[ℂ] EdgeSpace V :=
    ∑ x : V, ketBra (szegedyEdgeState P x) (szegedyEdgeState P x)
  have hQ2 : Q (Q ψ) = Q ψ := by
    simp only [Q, LinearMap.sum_apply, map_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_eq_single x]
    · rw [← LinearMap.comp_apply, ketBra_comp_ketBra, inner_szegedyEdgeState hP,
        ite_eq_left_iff.mpr fun hc ↦ (hc rfl).elim, one_smul]
    · intro y _ hy
      rw [← LinearMap.comp_apply, ketBra_comp_ketBra, inner_szegedyEdgeState hP,
        ite_eq_right_iff.mpr fun hc ↦ (hy hc).elim]; simp
    · intro h; exact False.elim (h (Finset.mem_univ x))
  rw [LinearMap.comp_apply, LinearMap.id_apply, szegedyDiffuser_def]
  change (2 : ℂ) • Q ((2 : ℂ) • Q ψ - ψ) - ((2 : ℂ) • Q ψ - ψ) = ψ
  rw [map_sub, map_smul, hQ2]; module

theorem inner_szegedyDiffuser {V : Type*} [Fintype V] [DecidableEq V] {P : Matrix V V ℝ}
    (hP : Matrix.IsColStochastic P) (ψ φ : EdgeSpace V) :
    ⟪szegedyDiffuser P ψ, szegedyDiffuser P φ⟫_ℂ = ⟪ψ, φ⟫_ℂ := by
  let Q : EdgeSpace V →ₗ[ℂ] EdgeSpace V :=
    ∑ x : V, ketBra (szegedyEdgeState P x) (szegedyEdgeState P x)
  have hQ_adj : ∀ u v : EdgeSpace V, ⟪Q u, v⟫_ℂ = ⟪u, Q v⟫_ℂ := fun u v ↦ by
    simp only [Q, LinearMap.sum_apply, sum_inner, inner_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ inner_ketBra_self_left _ _ _
  have hadj : ⟪szegedyDiffuser P ψ, szegedyDiffuser P φ⟫_ℂ =
      ⟪ψ, szegedyDiffuser P (szegedyDiffuser P φ)⟫_ℂ := by
    change ⟪(2 : ℂ) • Q ψ - ψ, (2 : ℂ) • Q φ - φ⟫_ℂ =
      ⟪ψ, (2 : ℂ) • Q ((2 : ℂ) • Q φ - φ) - ((2 : ℂ) • Q φ - φ)⟫_ℂ
    rw [inner_sub_left, inner_smul_left, map_ofNat (starRingEnd ℂ) 2,
      hQ_adj ψ ((2 : ℂ) • Q φ - φ)]; simp only [inner_sub_right, inner_smul_right]
  rw [hadj, ← LinearMap.comp_apply, szegedyDiffuser_comp_self hP, LinearMap.id_apply]

/-- Unitary `LinearIsometryEquiv` for `szegedyDiffuser P` when $P$ is column-stochastic. -/
noncomputable def szegedyDiffuserUnitary {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : Matrix.IsColStochastic P) : EdgeSpace V ≃ₗᵢ[ℂ] EdgeSpace V :=
  LinearEquiv.isometryOfInner
    (LinearEquiv.ofLinearMap (szegedyDiffuser P) (szegedyDiffuser P)
      (szegedyDiffuser_comp_self hP) (szegedyDiffuser_comp_self hP))
    (inner_szegedyDiffuser hP)
@[simp] theorem szegedyDiffuserUnitary_apply {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : Matrix.IsColStochastic P) (ψ : EdgeSpace V) :
    szegedyDiffuserUnitary hP ψ = szegedyDiffuser P ψ := by rw [szegedyDiffuserUnitary]; rfl

/-- Szegedy quantum walk operator $U^{(w)} = S U^{(d)}$ on `EdgeSpace V`. -/
noncomputable def szegedyWalk {V : Type*} [Fintype V] [DecidableEq V] (P : Matrix V V ℝ) :
    EdgeSpace V →ₗ[ℂ] EdgeSpace V := szegedySwap.toLinearMap.comp (szegedyDiffuser P)
theorem szegedyWalk_def {V : Type*} [Fintype V] [DecidableEq V] (P : Matrix V V ℝ) :
    szegedyWalk P = szegedySwap.toLinearMap.comp (szegedyDiffuser P) := by rw [szegedyWalk]
@[simp, grind =] theorem szegedyWalk_apply {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (ψ : EdgeSpace V) :
    szegedyWalk P ψ = szegedySwap (szegedyDiffuser P ψ) := by
  rw [szegedyWalk_def, LinearMap.comp_apply]; rfl

/-- Unitary `LinearIsometryEquiv` for `szegedyWalk P` when $P$ is column-stochastic. -/
noncomputable def szegedyWalkUnitary {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : Matrix.IsColStochastic P) : EdgeSpace V ≃ₗᵢ[ℂ] EdgeSpace V :=
  (szegedyDiffuserUnitary hP).trans szegedySwap
@[simp] theorem szegedyWalkUnitary_apply {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : Matrix.IsColStochastic P) (ψ : EdgeSpace V) :
    szegedyWalkUnitary hP ψ = szegedyWalk P ψ := by
  rw [szegedyWalkUnitary, LinearIsometryEquiv.trans_apply, szegedyDiffuserUnitary_apply,
    szegedyWalk_def, LinearMap.comp_apply]; rfl

/-- Szegedy search oracle $U^{(o)} = I - 2 \sum_{y \in V} |x^*, y\rangle\langle x^*, y|$. -/
noncomputable def szegedyOracle {V : Type*} [Fintype V] [DecidableEq V] (xStar : V) :
    EdgeSpace V →ₗ[ℂ] EdgeSpace V :=
  LinearMap.id - (2 : ℂ) • ∑ y : V, ketBra (edgeKet xStar y) (edgeKet xStar y)
theorem szegedyOracle_def {V : Type*} [Fintype V] [DecidableEq V] (xStar : V) :
    szegedyOracle xStar =
      LinearMap.id - (2 : ℂ) • ∑ y : V, ketBra (edgeKet xStar y) (edgeKet xStar y) := by
  rw [szegedyOracle]
@[simp, grind =] theorem szegedyOracle_apply {V : Type*} [Fintype V] [DecidableEq V] (xStar : V)
    (ψ : EdgeSpace V) (x y : V) :
    (szegedyOracle xStar ψ).ofLp (x, y) = if x = xStar then -ψ.ofLp (x, y) else ψ.ofLp (x, y) := by
  simp only [szegedyOracle_def, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smul_apply,
    LinearMap.sum_apply, WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_sum, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, Finset.sum_apply, ketBra_apply, edgeKet_def,
    EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.ofLp_single, Pi.single_apply,
    Prod.ext_iff]
  by_cases hx : x = xStar
  · subst hx
    rw [Finset.sum_eq_single y (fun _ _ hy ↦ by simp [Ne.symm hy])
      (fun h ↦ False.elim (h (Finset.mem_univ y)))]; simp; ring
  · rw [Finset.sum_eq_zero fun _ _ ↦ by simp [hx]]; simp [hx]

theorem szegedyOracle_eq_phaseFlip {V : Type*} [Fintype V] [DecidableEq V] (xStar : V)
    (ψ : EdgeSpace V) :
    szegedyOracle xStar ψ = QuantumQuery.phaseFlip (fun e : V × V ↦ e.1 = xStar) ψ := by
  ext ⟨x, y⟩; rw [szegedyOracle_apply, QuantumQuery.phaseFlip_apply]

/-- Unitary `LinearIsometryEquiv` for `szegedyOracle xStar`. -/
noncomputable def szegedyOracleUnitary {V : Type*} [Fintype V] [DecidableEq V] (xStar : V) :
    EdgeSpace V ≃ₗᵢ[ℂ] EdgeSpace V := QuantumQuery.phaseFlip (fun e : V × V ↦ e.1 = xStar)
@[simp] theorem szegedyOracleUnitary_apply {V : Type*} [Fintype V] [DecidableEq V] (xStar : V)
    (ψ : EdgeSpace V) : szegedyOracleUnitary xStar ψ = szegedyOracle xStar ψ :=
  (szegedyOracle_eq_phaseFlip xStar ψ).symm

/-- Szegedy quantum walk search operator $U^{(s)} = U^{(o)} U^{(w)} U^{(w)}$. -/
noncomputable def szegedySearch {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (xStar : V) : EdgeSpace V →ₗ[ℂ] EdgeSpace V :=
  (szegedyOracle xStar).comp ((szegedyWalk P).comp (szegedyWalk P))
theorem szegedySearch_def {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (xStar : V) :
    szegedySearch P xStar = (szegedyOracle xStar).comp ((szegedyWalk P).comp (szegedyWalk P)) := by
  rw [szegedySearch]
@[simp, grind =] theorem szegedySearch_apply {V : Type*} [Fintype V] [DecidableEq V]
    (P : Matrix V V ℝ) (xStar : V) (ψ : EdgeSpace V) :
    szegedySearch P xStar ψ = szegedyOracle xStar (szegedyWalk P (szegedyWalk P ψ)) := by
  rw [szegedySearch_def, LinearMap.comp_apply, LinearMap.comp_apply]

/-- Unitary `LinearIsometryEquiv` for `szegedySearch P xStar` when $P$ is column-stochastic. -/
noncomputable def szegedySearchUnitary {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : Matrix.IsColStochastic P) (xStar : V) :
    EdgeSpace V ≃ₗᵢ[ℂ] EdgeSpace V :=
  ((szegedyWalkUnitary hP).trans (szegedyWalkUnitary hP)).trans (szegedyOracleUnitary xStar)
@[simp] theorem szegedySearchUnitary_apply {V : Type*} [Fintype V] [DecidableEq V]
    {P : Matrix V V ℝ} (hP : Matrix.IsColStochastic P) (xStar : V) (ψ : EdgeSpace V) :
    szegedySearchUnitary hP xStar ψ = szegedySearch P xStar ψ := by
  simp [szegedySearchUnitary, szegedySearch_def]

/-- Uniform random-walk transition matrix $P_{yx} = A_{yx} / \deg(x)$ on `G : SimpleGraph V`. -/
noncomputable def graphTransitionMatrix {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Matrix V V ℝ := Matrix.of fun y x ↦ G.adjMatrix ℝ y x / (G.degree x : ℝ)
@[simp, grind =] theorem graphTransitionMatrix_apply {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (y x : V) :
    graphTransitionMatrix G y x = G.adjMatrix ℝ y x / (G.degree x : ℝ) := by
  rw [graphTransitionMatrix, Matrix.of_apply]
theorem graphTransitionMatrix_nonneg {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (y x : V) : 0 ≤ graphTransitionMatrix G y x := by
  rw [graphTransitionMatrix_apply]; refine div_nonneg ?_ (Nat.cast_nonneg _)
  rw [SimpleGraph.adjMatrix_apply]; split_ifs <;> norm_num

/-- `graphTransitionMatrix G` is column-stochastic when every vertex has positive degree. -/
theorem isColumnStochastic_graphTransitionMatrix {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hdeg : ∀ x : V, 0 < G.degree x) :
    Matrix.IsColStochastic (graphTransitionMatrix G) := by
  rw [Matrix.isColStochastic_iff]
  refine ⟨graphTransitionMatrix_nonneg G, fun x ↦ ?_⟩
  simp_rw [graphTransitionMatrix_apply]; rw [← Finset.sum_div]
  have hsum : ∑ y : V, G.adjMatrix ℝ y x = (G.degree x : ℝ) := by
    have hT : ∀ y : V, G.adjMatrix ℝ y x = G.adjMatrix ℝ x y := fun y ↦ by
      rw [← Matrix.transpose_apply (G.adjMatrix ℝ) x y, G.transpose_adjMatrix]
    simp_rw [hT]; simpa [dotProduct, G.card_neighborFinset_eq_degree] using
      G.adjMatrix_dotProduct (α := ℝ) x (Function.const V (1 : ℝ))
  rw [hsum, div_self (Nat.cast_ne_zero.mpr (hdeg x).ne')]

/-! ### 5. Two-register `QubitSpace (n + n)` to `EdgeSpace (Fin (2 ^ n))` bridge -/

/-- Equivalence splitting `Fin (n + n) → Bool` into first and second $n$-qubit registers. -/
def twoRegBitEquiv (n : ℕ) : (Fin (n + n) → Bool) ≃ (Fin n → Bool) × (Fin n → Bool) where
  toFun x := (fun i ↦ x (Fin.castAdd n i), fun j ↦ x (Fin.natAdd n j))
  invFun p := Fin.append p.1 p.2
  left_inv _ := Fin.append_castAdd_natAdd
  right_inv p := Prod.ext (funext (Fin.append_left p.1 p.2)) (funext (Fin.append_right p.1 p.2))
@[simp] theorem twoRegBitEquiv_apply (n : ℕ) (x : Fin (n + n) → Bool) :
    twoRegBitEquiv n x = (fun i ↦ x (Fin.castAdd n i), fun j ↦ x (Fin.natAdd n j)) := by
  rw [twoRegBitEquiv]; rfl
@[simp] theorem twoRegBitEquiv_symm_apply (n : ℕ) (p : (Fin n → Bool) × (Fin n → Bool)) :
    (twoRegBitEquiv n).symm p = Fin.append p.1 p.2 := by rw [twoRegBitEquiv]; rfl

/-- Equivalence identifying `Fin (n + n) → Bool` with `Fin (2 ^ n) × Fin (2 ^ n)`. -/
noncomputable def twoRegFinEquiv (n : ℕ) : (Fin (n + n) → Bool) ≃ Fin (2 ^ n) × Fin (2 ^ n) :=
  (twoRegBitEquiv n).trans ((bitVecEquivFin n).prodCongr (bitVecEquivFin n))
@[simp] theorem twoRegFinEquiv_apply (n : ℕ) (x : Fin (n + n) → Bool) :
    twoRegFinEquiv n x =
      (bitVecEquivFin n (fun i ↦ x (Fin.castAdd n i)),
        bitVecEquivFin n (fun j ↦ x (Fin.natAdd n j))) := by
  rw [twoRegFinEquiv]; rfl
@[simp] theorem twoRegFinEquiv_symm_apply (n : ℕ) (p : Fin (2 ^ n) × Fin (2 ^ n)) :
    (twoRegFinEquiv n).symm p =
      Fin.append ((bitVecEquivFin n).symm p.1) ((bitVecEquivFin n).symm p.2) := by
  rw [twoRegFinEquiv]; rfl

/-- Unitary equivalence `QubitSpace n ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (2 ^ n))`. -/
noncomputable def regEquivVertex (n : ℕ) : QubitSpace n ≃ₗᵢ[ℂ] EuclideanSpace ℂ (Fin (2 ^ n)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (bitVecEquivFin n)
@[simp] theorem regEquivVertex_apply (n : ℕ) (ψ : QubitSpace n) (k : Fin (2 ^ n)) :
    (regEquivVertex n ψ).ofLp k = ψ.ofLp ((bitVecEquivFin n).symm k) := by rw [regEquivVertex]; rfl
@[simp] theorem regEquivVertex_symm_apply (n : ℕ) (φ : EuclideanSpace ℂ (Fin (2 ^ n)))
    (x : Fin n → Bool) : ((regEquivVertex n).symm φ).ofLp x = φ.ofLp (bitVecEquivFin n x) := by
  rw [regEquivVertex, LinearIsometryEquiv.piLpCongrLeft_symm]; rfl
@[simp] theorem regEquivVertex_ket (n : ℕ) (x : Fin n → Bool) :
    regEquivVertex n (ket x) = EuclideanSpace.single (bitVecEquivFin n x) 1 := by
  rw [regEquivVertex, ket_def, EuclideanSpace.piLpCongrLeft_single]

/-- Unitary bridge `QubitSpace (n + n) ≃ₗᵢ[ℂ] EdgeSpace (Fin (2 ^ n))` via `bitVecEquivFin n`. -/
noncomputable def twoRegEquivEdge (n : ℕ) : QubitSpace (n + n) ≃ₗᵢ[ℂ] EdgeSpace (Fin (2 ^ n)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (twoRegFinEquiv n)
@[simp] theorem twoRegEquivEdge_apply (n : ℕ) (ψ : QubitSpace (n + n)) (u v : Fin (2 ^ n)) :
    (twoRegEquivEdge n ψ).ofLp (u, v) =
      ψ.ofLp (Fin.append ((bitVecEquivFin n).symm u) ((bitVecEquivFin n).symm v)) := by
  rw [twoRegEquivEdge]; rfl
@[simp] theorem twoRegEquivEdge_symm_apply (n : ℕ) (φ : EdgeSpace (Fin (2 ^ n)))
    (x : Fin (n + n) → Bool) : ((twoRegEquivEdge n).symm φ).ofLp x =
      φ.ofLp (bitVecEquivFin n (fun i ↦ x (Fin.castAdd n i)),
        bitVecEquivFin n (fun j ↦ x (Fin.natAdd n j))) := by
  rw [twoRegEquivEdge, LinearIsometryEquiv.piLpCongrLeft_symm]; rfl
@[simp] theorem twoRegEquivEdge_ket (n : ℕ) (x : Fin (n + n) → Bool) :
    twoRegEquivEdge n (ket x) = edgeKet (bitVecEquivFin n (fun i ↦ x (Fin.castAdd n i)))
      (bitVecEquivFin n (fun j ↦ x (Fin.natAdd n j))) := by
  rw [twoRegEquivEdge, ket_def, EuclideanSpace.piLpCongrLeft_single, edgeKet_def]; rfl
@[simp] theorem twoRegEquivEdge_symm_edgeKet (n : ℕ) (u v : Fin (2 ^ n)) :
    (twoRegEquivEdge n).symm (edgeKet u v) =
      ket (Fin.append ((bitVecEquivFin n).symm u) ((bitVecEquivFin n).symm v)) := by
  refine (twoRegEquivEdge n).symm_apply_eq.mpr ?_
  rw [twoRegEquivEdge_ket, show (fun i ↦ Fin.append ((bitVecEquivFin n).symm u)
      ((bitVecEquivFin n).symm v) (Fin.castAdd n i)) = (bitVecEquivFin n).symm u from
        funext (Fin.append_left _ _),
    show (fun j ↦ Fin.append ((bitVecEquivFin n).symm u) ((bitVecEquivFin n).symm v)
      (Fin.natAdd n j)) = (bitVecEquivFin n).symm v from funext (Fin.append_right _ _),
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem twoRegEquivEdge_pureQubitState_append (n : ℕ) (a b : Fin n → Bool → ℂ) :
    twoRegEquivEdge n (pureQubitState (Fin.append a b)) =
      prodKet (regEquivVertex n (pureQubitState a)) (regEquivVertex n (pureQubitState b)) := by
  ext ⟨u, v⟩
  rw [twoRegEquivEdge_apply, prodKet_apply, regEquivVertex_apply, regEquivVertex_apply,
    pureQubitState_apply, pureQubitState_apply, pureQubitState_apply, Fin.prod_univ_add]
  congr 1
  · exact Finset.prod_congr rfl fun _ _ ↦ by rw [Fin.append_left, Fin.append_left]
  · exact Finset.prod_congr rfl fun _ _ ↦ by rw [Fin.append_right, Fin.append_right]
@[simp] theorem twoRegEquivEdge_symm_prodKet_pureQubitState (n : ℕ) (a b : Fin n → Bool → ℂ) :
    (twoRegEquivEdge n).symm
        (prodKet (regEquivVertex n (pureQubitState a)) (regEquivVertex n (pureQubitState b))) =
      pureQubitState (Fin.append a b) :=
  (twoRegEquivEdge n).symm_apply_eq.mpr (twoRegEquivEdge_pureQubitState_append n a b).symm

/-- Pulling back `prodKet u v` along `(twoRegEquivEdge n).symm` has `cpRank` bounded by the
product of the register CP ranks. -/
theorem cpRank_twoRegEquivEdge_symm_prodKet_le {n : ℕ} [NeZero n]
    (u v : EuclideanSpace ℂ (Fin (2 ^ n))) :
    cpRank ((twoRegEquivEdge n).symm (prodKet u v)) ≤
      cpRank ((regEquivVertex n).symm u) * cpRank ((regEquivVertex n).symm v) := by
  have _ : NeZero (n + n) := ⟨by have := NeZero.pos n; omega⟩
  let R₁ := cpRank ((regEquivVertex n).symm u); let R₂ := cpRank ((regEquivVertex n).symm v)
  obtain ⟨A, hA⟩ := hasCPRankAtMost_iff.mp (cpRank_le_iff.mp (le_refl R₁))
  obtain ⟨B, hB⟩ := hasCPRankAtMost_iff.mp (cpRank_le_iff.mp (le_refl R₂))
  have hu : u = ∑ r : Fin R₁, regEquivVertex n (pureQubitState (fun i b ↦ A i b r)) := by
    rw [← (regEquivVertex n).apply_symm_apply u, ← hA, cpEval_def, map_sum]
  have hv : v = ∑ s : Fin R₂, regEquivVertex n (pureQubitState (fun i b ↦ B i b s)) := by
    rw [← (regEquivVertex n).apply_symm_apply v, ← hB, cpEval_def, map_sum]
  have hprod : (twoRegEquivEdge n).symm (prodKet u v) = ∑ r : Fin R₁, ∑ s : Fin R₂,
      pureQubitState (Fin.append (fun i b ↦ A i b r) (fun i b ↦ B i b s)) := by
    apply (twoRegEquivEdge n).injective; rw [LinearIsometryEquiv.apply_symm_apply]
    conv_lhs => rw [hu, hv]
    ext ⟨p, q⟩; simp only [prodKet_apply, WithLp.ofLp_sum, Finset.sum_apply, map_sum,
      twoRegEquivEdge_pureQubitState_append]
    exact (Finset.sum_mul _ _ _).trans (Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _)
  rw [hprod]
  calc cpRank (∑ r, ∑ s, pureQubitState (Fin.append (fun i b ↦ A i b r) (fun i b ↦ B i b s)))
      ≤ ∑ r, cpRank (∑ s, pureQubitState (Fin.append (fun i b ↦ A i b r)
          (fun i b ↦ B i b s))) := cpRank_sum_le _ _
    _ ≤ ∑ _r, R₂ := Finset.sum_le_sum fun _ _ ↦ (cpRank_sum_le _ _).trans
          ((Finset.sum_le_sum fun _ _ ↦ cpRank_pureQubitState_le_one _).trans (by simp))
    _ = R₁ * R₂ := by simp

end Papers.arxiv_2104_11396
