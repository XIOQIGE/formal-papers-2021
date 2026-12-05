module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangyang Zhang, Chao Shen, Bo Ai, Zhangdui
   Zhong, "Robust Symbol-Level Precoding and Passive Beamforming for IRS-Aided Communications",
   arXiv:2108.13782 (v1), https://arxiv.org/abs/2108.13782. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2108_13782.RobustReformulation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Topology.Algebra.Module.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Positivity

/-!
# Single-User BPSK Beamforming and Semidefinite Relaxation (Section III.A & Appendix A)

This module formalizes Section III.A (Eqs. (22)–(30), Lemma 1), Section III.C rank-two recovery,
and Appendix A (Eqs. (64)–(69)) of Guangyang Zhang, Chao Shen, Bo Ai, and Zhangdui Zhong,
*Robust Symbol-Level Precoding and Passive Beamforming for IRS-Aided Communications*
(`arXiv:2108.13782v1`).

All Euclidean vector norms use Mathlib's canonical `EuclideanSpace` norm `‖WithLp.toLp 2 v‖`,
positive semidefiniteness uses `Matrix.PosSemidef`, matrix rank uses `Matrix.rank`, and
spectral decompositions use `Matrix.IsHermitian.eigenvectorBasis`. All proofs use only standard
Lean axioms.

## Main declarations

* `bpskA`, `bpskD`, `bpskD_eq_fromBlocks`, `bpskD_eq_kronecker`, `norm_vecMul_bpskD`,
  `IsSingleUserBPSKFeasible`, `IsSingleUserBPSKSimplifiedFeasible`,
  `isSingleUserBPSKFeasible_iff_socp`, `isSingleUserBPSKFeasible_iff_simplified`:
  BPSK specialization and equivalence of Problems (22) and (23).
* `bpskEffectiveChannel`, `mrtBeamformer`, `IsMRTFeasible`, `exists_mrtFeasible_of_simplified`,
  `simplified_of_mrtFeasible`, `mrtOptimalPower`, `mrtOptimalPower_constraint_eq`,
  `isMRTFeasible_mrtOptimalPower`, `mrtOptimalPower_le_of_isMRTFeasible`,
  `mrtOptimalPower_antitone_norm_sq`:
  MRT beamformer optimality and equivalence of Problems (23), (24), and (26).
* `sdrWeightMat`, `IsSDRFeasible`, `IsRankOneSDRFeasible`, `isRankOneSDRFeasible_vecMulVec`,
  `exists_vecMulVec_of_isRankOneSDRFeasible`, `IsSDROptimal`, `convex_isSDRFeasible`:
  SDR reformulation (Problems (27)–(28)) and equivalence between Problems (26) and (27).
* `sdrWeightMat_realMat_eq_fromBlocks`, `symplecticRot`, `dotProduct_symplecticRot_self`,
  `norm_sq_symplecticRot`, `linearIndependent_pair_symplecticRot`,
  `trace_sdrWeightMat_vecMulVec_symplecticRot`, `trace_modulusSelector_vecMulVec_symplecticRot`,
  `isSDRFeasible_half_one`, `isCompact_isSDRFeasible`, `exists_isSDROptimal`,
  `lemma1_infinite_optimal_sdr`, `lemma1_sdr_rank_reduction`, `lemma1_rank_two_recovery`:
  Appendix A block structure, compactness/existence of optimal SDR solutions, and Lemma 1.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2108_13782

/-! ### Private Linear-Algebra & Topology Helpers -/

private theorem norm_toLp_pos_of_ne_zero {ι : Type*} [Fintype ι] {v : ι → ℝ} (hv : v ≠ 0) :
    0 < ‖WithLp.toLp 2 v‖ :=
  norm_pos_iff.mpr (fun h ↦ hv (congrArg WithLp.ofLp h))

private theorem dotProduct_le_norm_mul_norm {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    dotProduct u v ≤ ‖WithLp.toLp 2 u‖ * ‖WithLp.toLp 2 v‖ := by
  have hinner : @inner ℝ _ _ (WithLp.toLp 2 u) (WithLp.toLp 2 v) = dotProduct u v := by
    rw [PiLp.inner_apply]
    simp [dotProduct, mul_comm]
  rw [← hinner]
  exact real_inner_le_norm (WithLp.toLp 2 u) (WithLp.toLp 2 v)

private theorem vecMulVec_mulVec {ι : Type*} [Fintype ι] (u x : ι → ℝ) :
    (Matrix.vecMulVec u u).mulVec x = (dotProduct u x) • u := by
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.mul_sum, mul_left_comm, mul_comm]

private theorem trace_mul_vecMulVec {ι : Type*} [Fintype ι] (A : Matrix ι ι ℝ) (v : ι → ℝ) :
    Matrix.trace (A * Matrix.vecMulVec v v) = dotProduct v (A.mulVec v) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    Matrix.mulVec]
  trans ∑ i, ∑ j, v j * (A j i * v i)
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl (fun j _ ↦ by ring))
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ ↦ by rw [Finset.mul_sum])

private theorem dotProduct_mulVec_transpose {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (x y : ι → ℝ) :
    dotProduct x (M.mulVec y) = dotProduct y (Mᵀ.mulVec x) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, dotProduct_comm]

private theorem continuous_matrix_entry {α β : Type*} (i : α) (j : β) :
    Continuous (fun M : Matrix α β ℝ ↦ M i j) :=
  (continuous_apply j).comp (continuous_apply i)

private theorem continuous_finset_sum_real {X ι : Type*} [TopologicalSpace X]
    (s : Finset ι) (f : ι → X → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have hcont : (fun x ↦ ∑ i ∈ insert a s, f i x) =
        fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x
      exact Finset.sum_insert ha
    rw [hcont]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-! ### 1. BPSK CIR Specialization (Section III, Eqs. (22)–(23)) -/

/-- BPSK CIR boundary normal vector $\mathbf{a} = [2, 0]^T$ for the single-hyperplane BPSK
constellation (Section III, Eq. (22) and Eq. (64)). -/
def bpskA : Unit ⊕ Unit → ℝ :=
  vec2 2 0

theorem bpskA_def : bpskA = vec2 2 0 := by
  rfl

@[simp, grind =]
theorem bpskA_inl (u : Unit) : bpskA (Sum.inl u) = 2 := by
  rw [bpskA_def, vec2_inl]

@[simp, grind =]
theorem bpskA_inr (u : Unit) : bpskA (Sum.inr u) = 0 := by
  rw [bpskA_def, vec2_inr]

/-- BPSK Kronecker-structured CIR matrix $\mathbf{D} = \mathrm{diag}(2, -2) \otimes \mathbf{I}_N$
(Section III and Appendix A, Eq. (64)). -/
def bpskD {N : Type*} [DecidableEq N] : Matrix (N ⊕ N) (N ⊕ N) ℝ :=
  cirMat bpskA

theorem bpskD_def {N : Type*} [DecidableEq N] :
    (bpskD : Matrix (N ⊕ N) (N ⊕ N) ℝ) = cirMat bpskA := by
  rfl

@[simp, grind =]
theorem bpskD_transpose {N : Type*} [DecidableEq N] :
    (bpskD (N := N))ᵀ = bpskD := by
  rw [bpskD_def, cirMat_transpose]

/-- Block-matrix identity for $\mathbf{D}$:
$\mathbf{D} = 2 \begin{bmatrix} \mathbf{I}_N & \mathbf{0} \\ \mathbf{0} & -\mathbf{I}_N
\end{bmatrix}$ (Appendix A, Eq. (64)). -/
theorem bpskD_eq_fromBlocks {N : Type*} [DecidableEq N] :
    (bpskD : Matrix (N ⊕ N) (N ⊕ N) ℝ) =
      (2 : ℝ) • Matrix.fromBlocks (1 : Matrix N N ℝ) 0 0 (-1) := by
  rw [bpskD_def, cirMat_def]
  ext (i | i) (j | j) <;> simp [bpskA_inl, bpskA_inr]

/-- Kronecker-product identity $\mathbf{D} = \mathrm{diag}(2, -2) \otimes \mathbf{I}_N$
under the canonical index equivalence `(Unit ⊕ Unit) × N ≃ N ⊕ N` (Section III). -/
theorem bpskD_eq_kronecker {N : Type*} [DecidableEq N] :
    let e : (Unit ⊕ Unit) × N ≃ N ⊕ N :=
      (Equiv.sumProdDistrib Unit Unit N).trans
        (Equiv.sumCongr (Equiv.punitProd N) (Equiv.punitProd N))
    Matrix.reindex e e
      ((Matrix.diagonal (vec2 (2 : ℝ) (-2))).kronecker (1 : Matrix N N ℝ)) =
      (bpskD : Matrix (N ⊕ N) (N ⊕ N) ℝ) := by
  intro e
  rw [bpskD_eq_fromBlocks]
  ext (i | i) (j | j)
  · by_cases h : i = j <;>
      simp [e, h, Matrix.kronecker, Matrix.diagonal]
  · simp [e, Matrix.kronecker, Matrix.diagonal]
  · simp [e, Matrix.kronecker, Matrix.diagonal]
  · by_cases h : i = j <;>
      simp [e, h, Matrix.kronecker, Matrix.diagonal]

/-- Norm identity $\|\tilde{\bm{\theta}}^T \mathbf{D}\|_2 = 2\sqrt{|N|}$ under unit-modulus
constraints $\|\mathbf{B}_n \tilde{\bm{\theta}}\|_2 = 1$ (Section III). -/
theorem norm_vecMul_bpskD {N : Type*} [Fintype N] [DecidableEq N]
    (θ_tilde : N ⊕ N → ℝ)
    (hθ : ∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ = 1) :
    ‖WithLp.toLp 2 (Matrix.vecMul θ_tilde bpskD)‖ = 2 * Real.sqrt (Fintype.card N) := by
  rw [bpskD_def, norm_vecMul_cirMat, norm_eq_sqrt_card_of_modulusSelector θ_tilde hθ]
  have ha : ‖WithLp.toLp 2 bpskA‖ = 2 := by
    have hsq : ‖WithLp.toLp 2 bpskA‖ ^ 2 = (2 : ℝ) ^ 2 := by
      rw [bpskA_def, norm_toLp_sq_vec2]
      norm_num
    have h := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by norm_num)] at h
  rw [ha]

/-- Feasibility predicate for the single-user BPSK robust beamforming problem
(Section III, Problem (22)). -/
def IsSingleUserBPSKFeasible {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (H_bar : Matrix (N ⊕ N) (M ⊕ M) ℝ) (δ ξ : ℝ)
    (x_tilde : M ⊕ M → ℝ) (θ_tilde : N ⊕ N → ℝ) : Prop :=
  δ * ‖WithLp.toLp 2 x_tilde‖ * ‖WithLp.toLp 2 (Matrix.vecMul θ_tilde bpskD)‖ ≤
      bilinearForm (Matrix.vecMul θ_tilde bpskD) H_bar x_tilde - ξ ∧
    ∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ = 1

theorem isSingleUserBPSKFeasible_def {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (H_bar : Matrix (N ⊕ N) (M ⊕ M) ℝ) (δ ξ : ℝ)
    (x_tilde : M ⊕ M → ℝ) (θ_tilde : N ⊕ N → ℝ) :
    IsSingleUserBPSKFeasible H_bar δ ξ x_tilde θ_tilde ↔
      δ * ‖WithLp.toLp 2 x_tilde‖ * ‖WithLp.toLp 2 (Matrix.vecMul θ_tilde bpskD)‖ ≤
          bilinearForm (Matrix.vecMul θ_tilde bpskD) H_bar x_tilde - ξ ∧
        ∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ = 1 :=
  Iff.rfl

/-- Problem (22) is the exact specialization of the SOCP reformulation Problem (21) to one user
and one BPSK CIR hyperplane (`K = Unit`, `S _ = Unit`, `a _ _ = bpskA`). -/
theorem isSingleUserBPSKFeasible_iff_socp {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (H_bar : Matrix (N ⊕ N) (M ⊕ M) ℝ) (δ ξ : ℝ)
    (x_tilde : M ⊕ M → ℝ) (θ_tilde : N ⊕ N → ℝ) :
    IsSingleUserBPSKFeasible H_bar δ ξ x_tilde θ_tilde ↔
      IsSOCPReformulatedFeasible (K := Unit) (S := fun _ ↦ Unit)
        (fun _ _ ↦ bpskA) (fun _ ↦ H_bar) (fun _ ↦ δ) (fun _ _ ↦ ξ) x_tilde θ_tilde := by
  rw [isSingleUserBPSKFeasible_def, isSOCPReformulatedFeasible_def, bpskD_def]
  simp

/-- Feasibility predicate for the simplified single-user BPSK problem obtained after substituting
$\|\tilde{\bm{\theta}}^T \mathbf{D}\|_2 = 2\sqrt{|N|}$ (Section III, Problem (23)). -/
def IsSingleUserBPSKSimplifiedFeasible {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (H_bar : Matrix (N ⊕ N) (M ⊕ M) ℝ) (δ ξ : ℝ)
    (x_tilde : M ⊕ M → ℝ) (θ_tilde : N ⊕ N → ℝ) : Prop :=
  2 * δ * Real.sqrt (Fintype.card N) * ‖WithLp.toLp 2 x_tilde‖ ≤
      bilinearForm (Matrix.vecMul θ_tilde bpskD) H_bar x_tilde - ξ ∧
    ∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ = 1

theorem isSingleUserBPSKSimplifiedFeasible_def {N M : Type*} [Fintype N] [DecidableEq N]
    [Fintype M] (H_bar : Matrix (N ⊕ N) (M ⊕ M) ℝ) (δ ξ : ℝ)
    (x_tilde : M ⊕ M → ℝ) (θ_tilde : N ⊕ N → ℝ) :
    IsSingleUserBPSKSimplifiedFeasible H_bar δ ξ x_tilde θ_tilde ↔
      2 * δ * Real.sqrt (Fintype.card N) * ‖WithLp.toLp 2 x_tilde‖ ≤
          bilinearForm (Matrix.vecMul θ_tilde bpskD) H_bar x_tilde - ξ ∧
        ∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ = 1 :=
  Iff.rfl

/-- Exact equivalence of the feasible sets of Problem (22) and Problem (23). -/
theorem isSingleUserBPSKFeasible_iff_simplified {N M : Type*} [Fintype N] [DecidableEq N]
    [Fintype M] (H_bar : Matrix (N ⊕ N) (M ⊕ M) ℝ) (δ ξ : ℝ)
    (x_tilde : M ⊕ M → ℝ) (θ_tilde : N ⊕ N → ℝ) :
    IsSingleUserBPSKFeasible H_bar δ ξ x_tilde θ_tilde ↔
      IsSingleUserBPSKSimplifiedFeasible H_bar δ ξ x_tilde θ_tilde := by
  rw [isSingleUserBPSKFeasible_def, isSingleUserBPSKSimplifiedFeasible_def]
  constructor
  · rintro ⟨hineq, hθ⟩
    refine ⟨?_, hθ⟩
    rw [norm_vecMul_bpskD θ_tilde hθ] at hineq
    linarith
  · rintro ⟨hineq, hθ⟩
    refine ⟨?_, hθ⟩
    rw [norm_vecMul_bpskD θ_tilde hθ]
    linarith

/-! ### 2. MRT Beamformer and Problems (24)–(26) (Section III.A) -/

/-- Effective realified channel row vector $\tilde{\bm{\theta}}^T \mathbf{D} \bar{\mathbf{H}}$
seen by the single-user BPSK precoder (Section III.A). -/
def bpskEffectiveChannel {N M : Type*} [Fintype N] [DecidableEq N]
    (H_bar : Matrix (N ⊕ N) (M ⊕ M) ℝ) (θ_tilde : N ⊕ N → ℝ) : M ⊕ M → ℝ :=
  Matrix.vecMul (Matrix.vecMul θ_tilde bpskD) H_bar

theorem bpskEffectiveChannel_def {N M : Type*} [Fintype N] [DecidableEq N]
    (H_bar : Matrix (N ⊕ N) (M ⊕ M) ℝ) (θ_tilde : N ⊕ N → ℝ) :
    bpskEffectiveChannel H_bar θ_tilde = Matrix.vecMul (Matrix.vecMul θ_tilde bpskD) H_bar := by
  rfl

theorem bilinearForm_bpskD_eq_dotProduct {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (H_bar : Matrix (N ⊕ N) (M ⊕ M) ℝ) (θ_tilde : N ⊕ N → ℝ) (x_tilde : M ⊕ M → ℝ) :
    bilinearForm (Matrix.vecMul θ_tilde bpskD) H_bar x_tilde =
      dotProduct (bpskEffectiveChannel H_bar θ_tilde) x_tilde := by
  rw [bilinearForm_def, bpskEffectiveChannel_def, Matrix.dotProduct_mulVec]

/-- Maximum ratio transmission (MRT) beamformer
$\tilde{\mathbf{x}}^\star = P \frac{\tilde{\bm{\theta}}^T \mathbf{D} \bar{\mathbf{H}}}
{\|\tilde{\bm{\theta}}^T \mathbf{D} \bar{\mathbf{H}}\|_2}$ (Section III.A). -/
noncomputable def mrtBeamformer {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (P : ℝ) (H_bar : Matrix (N ⊕ N) (M ⊕ M) ℝ) (θ_tilde : N ⊕ N → ℝ) : M ⊕ M → ℝ :=
  (P / ‖WithLp.toLp 2 (bpskEffectiveChannel H_bar θ_tilde)‖) •
    bpskEffectiveChannel H_bar θ_tilde

theorem mrtBeamformer_def {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (P : ℝ) (H_bar : Matrix (N ⊕ N) (M ⊕ M) ℝ) (θ_tilde : N ⊕ N → ℝ) :
    mrtBeamformer P H_bar θ_tilde =
      (P / ‖WithLp.toLp 2 (bpskEffectiveChannel H_bar θ_tilde)‖) •
        bpskEffectiveChannel H_bar θ_tilde := by
  rfl

/-- For $P \ge 0$ and a nonzero effective channel, the MRT beamformer has Euclidean norm $P$. -/
theorem norm_mrtBeamformer {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    {P : ℝ} (hP : 0 ≤ P) (H_bar : Matrix (N ⊕ N) (M ⊕ M) ℝ) (θ_tilde : N ⊕ N → ℝ)
    (hch : bpskEffectiveChannel H_bar θ_tilde ≠ 0) :
    ‖WithLp.toLp 2 (mrtBeamformer P H_bar θ_tilde)‖ = P := by
  have hpos : 0 < ‖WithLp.toLp 2 (bpskEffectiveChannel H_bar θ_tilde)‖ :=
    norm_toLp_pos_of_ne_zero hch
  rw [mrtBeamformer_def, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hP hpos.le), div_mul_cancel₀ P hpos.ne']

/-- Inner product of the effective channel with the MRT beamformer achieves the Cauchy–Schwarz
upper bound $P \|\tilde{\bm{\theta}}^T \mathbf{D} \bar{\mathbf{H}}\|_2$. -/
theorem dotProduct_bpskEffectiveChannel_mrtBeamformer {N M : Type*} [Fintype N] [DecidableEq N]
    [Fintype M] (P : ℝ) (H_bar : Matrix (N ⊕ N) (M ⊕ M) ℝ) (θ_tilde : N ⊕ N → ℝ)
    (hch : bpskEffectiveChannel H_bar θ_tilde ≠ 0) :
    dotProduct (bpskEffectiveChannel H_bar θ_tilde) (mrtBeamformer P H_bar θ_tilde) =
      P * ‖WithLp.toLp 2 (bpskEffectiveChannel H_bar θ_tilde)‖ := by
  have hpos : 0 < ‖WithLp.toLp 2 (bpskEffectiveChannel H_bar θ_tilde)‖ :=
    norm_toLp_pos_of_ne_zero hch
  rw [mrtBeamformer_def, dotProduct_smul, smul_eq_mul, ← norm_toLp_sq_eq_dotProduct]
  field_simp [hpos.ne']

/-- Feasibility predicate for the MRT power-minimization Problem (24) (Section III.A). -/
def IsMRTFeasible {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (H_bar : Matrix (N ⊕ N) (M ⊕ M) ℝ) (δ ξ P : ℝ) (θ_tilde : N ⊕ N → ℝ) : Prop :=
  0 < P ∧
    ξ / P + 2 * δ * Real.sqrt (Fintype.card N) ≤
      ‖WithLp.toLp 2 (bpskEffectiveChannel H_bar θ_tilde)‖ ∧
    ∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ = 1

theorem isMRTFeasible_def {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (H_bar : Matrix (N ⊕ N) (M ⊕ M) ℝ) (δ ξ P : ℝ) (θ_tilde : N ⊕ N → ℝ) :
    IsMRTFeasible H_bar δ ξ P θ_tilde ↔
      0 < P ∧
        ξ / P + 2 * δ * Real.sqrt (Fintype.card N) ≤
          ‖WithLp.toLp 2 (bpskEffectiveChannel H_bar θ_tilde)‖ ∧
        ∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ = 1 :=
  Iff.rfl

/-- Forward direction between Problem (23) and Problem (24): any nonzero feasible beamformer for
Problem (23) yields a feasible solution $(P, \tilde{\bm{\theta}})$ to Problem (24) with
$P = \|\tilde{\mathbf{x}}\|_2$. -/
theorem exists_mrtFeasible_of_simplified {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    {H_bar : Matrix (N ⊕ N) (M ⊕ M) ℝ} {δ ξ : ℝ}
    {x_tilde : M ⊕ M → ℝ} {θ_tilde : N ⊕ N → ℝ}
    (hx : x_tilde ≠ 0) (hfeas : IsSingleUserBPSKSimplifiedFeasible H_bar δ ξ x_tilde θ_tilde) :
    ∃ P : ℝ, P = ‖WithLp.toLp 2 x_tilde‖ ∧ IsMRTFeasible H_bar δ ξ P θ_tilde := by
  refine ⟨‖WithLp.toLp 2 x_tilde‖, rfl, ?_⟩
  rcases (isSingleUserBPSKSimplifiedFeasible_def ..).mp hfeas with ⟨hineq, hθ⟩
  have hP : 0 < ‖WithLp.toLp 2 x_tilde‖ := norm_toLp_pos_of_ne_zero hx
  rw [bilinearForm_bpskD_eq_dotProduct] at hineq
  have hcs := dotProduct_le_norm_mul_norm (bpskEffectiveChannel H_bar θ_tilde) x_tilde
  have hmul :
      (ξ / ‖WithLp.toLp 2 x_tilde‖ + 2 * δ * Real.sqrt (Fintype.card N)) *
        ‖WithLp.toLp 2 x_tilde‖ ≤
      ‖WithLp.toLp 2 (bpskEffectiveChannel H_bar θ_tilde)‖ * ‖WithLp.toLp 2 x_tilde‖ := by
    have hdiv : ξ / ‖WithLp.toLp 2 x_tilde‖ * ‖WithLp.toLp 2 x_tilde‖ = ξ :=
      div_mul_cancel₀ ξ hP.ne'
    nlinarith
  exact ⟨hP, le_of_mul_le_mul_right hmul hP, hθ⟩

/-- Backward direction between Problem (24) and Problem (23): when $\delta \ge 0$ and $\xi > 0$,
any feasible $(P, \tilde{\bm{\theta}})$ of Problem (24) induces a feasible MRT beamformer for
Problem (23) with Euclidean norm equal to $P$. -/
theorem simplified_of_mrtFeasible {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    {H_bar : Matrix (N ⊕ N) (M ⊕ M) ℝ} {δ ξ P : ℝ} {θ_tilde : N ⊕ N → ℝ}
    (hδ : 0 ≤ δ) (hξ : 0 < ξ) (hfeas : IsMRTFeasible H_bar δ ξ P θ_tilde) :
    IsSingleUserBPSKSimplifiedFeasible H_bar δ ξ (mrtBeamformer P H_bar θ_tilde) θ_tilde ∧
      ‖WithLp.toLp 2 (mrtBeamformer P H_bar θ_tilde)‖ = P := by
  rcases (isMRTFeasible_def ..).mp hfeas with ⟨hP, hineq, hθ⟩
  have hch_pos : 0 < ‖WithLp.toLp 2 (bpskEffectiveChannel H_bar θ_tilde)‖ := by
    have h1 : 0 < ξ / P := div_pos hξ hP
    have h2 : 0 ≤ 2 * δ * Real.sqrt (Fintype.card N) := by positivity
    linarith
  have hch : bpskEffectiveChannel H_bar θ_tilde ≠ 0 := by
    intro hzero
    rw [hzero] at hch_pos
    simp at hch_pos
  have hnorm : ‖WithLp.toLp 2 (mrtBeamformer P H_bar θ_tilde)‖ = P :=
    norm_mrtBeamformer hP.le H_bar θ_tilde hch
  refine ⟨⟨?_, hθ⟩, hnorm⟩
  rw [hnorm, bilinearForm_bpskD_eq_dotProduct,
    dotProduct_bpskEffectiveChannel_mrtBeamformer P H_bar θ_tilde hch]
  have hmul := mul_le_mul_of_nonneg_right hineq hP.le
  have hdiv : ξ / P * P = ξ := div_mul_cancel₀ ξ hP.ne'
  nlinarith

/-- Closed-form optimal transmit power
$P^\star(\tilde{\bm{\theta}}) = \frac{\xi}{\|\tilde{\bm{\theta}}^T \mathbf{D} \bar{\mathbf{H}}\|_2
- 2\delta\sqrt{|N|}}$ for a given phase-shift vector $\tilde{\bm{\theta}}$ (Section III.A,
Eq. (25)). -/
noncomputable def mrtOptimalPower {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (δ ξ : ℝ) (H_bar : Matrix (N ⊕ N) (M ⊕ M) ℝ) (θ_tilde : N ⊕ N → ℝ) : ℝ :=
  ξ / (‖WithLp.toLp 2 (bpskEffectiveChannel H_bar θ_tilde)‖ - 2 * δ * Real.sqrt (Fintype.card N))

theorem mrtOptimalPower_def {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (δ ξ : ℝ) (H_bar : Matrix (N ⊕ N) (M ⊕ M) ℝ) (θ_tilde : N ⊕ N → ℝ) :
    mrtOptimalPower δ ξ H_bar θ_tilde =
      ξ / (‖WithLp.toLp 2 (bpskEffectiveChannel H_bar θ_tilde)‖ -
        2 * δ * Real.sqrt (Fintype.card N)) := by
  rfl

/-- Positivity of $P^\star(\tilde{\bm{\theta}})$ under the strict feasibility gap condition
$\|\tilde{\bm{\theta}}^T \mathbf{D} \bar{\mathbf{H}}\|_2 > 2\delta\sqrt{|N|}$ and $\xi > 0$. -/
theorem mrtOptimalPower_pos {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    {δ ξ : ℝ} (hξ : 0 < ξ) (H_bar : Matrix (N ⊕ N) (M ⊕ M) ℝ) (θ_tilde : N ⊕ N → ℝ)
    (hgap : 2 * δ * Real.sqrt (Fintype.card N) <
      ‖WithLp.toLp 2 (bpskEffectiveChannel H_bar θ_tilde)‖) :
    0 < mrtOptimalPower δ ξ H_bar θ_tilde := by
  rw [mrtOptimalPower_def]
  exact div_pos hξ (sub_pos.mpr hgap)

/-- Under $\xi > 0$ and the strict gap condition, $P^\star(\tilde{\bm{\theta}})$ achieves equality
in the MRT constraint Eq. (24b) (Section III.A, Eq. (25)). -/
theorem mrtOptimalPower_constraint_eq {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    {δ ξ : ℝ} (hξ : 0 < ξ) (H_bar : Matrix (N ⊕ N) (M ⊕ M) ℝ) (θ_tilde : N ⊕ N → ℝ)
    (hgap : 2 * δ * Real.sqrt (Fintype.card N) <
      ‖WithLp.toLp 2 (bpskEffectiveChannel H_bar θ_tilde)‖) :
    ξ / mrtOptimalPower δ ξ H_bar θ_tilde + 2 * δ * Real.sqrt (Fintype.card N) =
      ‖WithLp.toLp 2 (bpskEffectiveChannel H_bar θ_tilde)‖ := by
  rw [mrtOptimalPower_def]
  have hsub : ‖WithLp.toLp 2 (bpskEffectiveChannel H_bar θ_tilde)‖ -
      2 * δ * Real.sqrt (Fintype.card N) ≠ 0 := (sub_pos.mpr hgap).ne'
  field_simp [hξ.ne', hsub]
  ring

/-- Under $\xi > 0$, the strict gap condition, and unit-modulus $\tilde{\bm{\theta}}$, the pair
$(P^\star(\tilde{\bm{\theta}}), \tilde{\bm{\theta}})$ is feasible for Problem (24). -/
theorem isMRTFeasible_mrtOptimalPower {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    {δ ξ : ℝ} (hξ : 0 < ξ) (H_bar : Matrix (N ⊕ N) (M ⊕ M) ℝ) (θ_tilde : N ⊕ N → ℝ)
    (hgap : 2 * δ * Real.sqrt (Fintype.card N) <
      ‖WithLp.toLp 2 (bpskEffectiveChannel H_bar θ_tilde)‖)
    (hθ : ∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ = 1) :
    IsMRTFeasible H_bar δ ξ (mrtOptimalPower δ ξ H_bar θ_tilde) θ_tilde :=
  ⟨mrtOptimalPower_pos hξ H_bar θ_tilde hgap,
    (mrtOptimalPower_constraint_eq hξ H_bar θ_tilde hgap).le, hθ⟩

/-- Optimality of $P^\star(\tilde{\bm{\theta}})$: for any feasible power $P$ in Problem (24)
under the strict gap condition $2\delta\sqrt{|N|} < \|\tilde{\bm{\theta}}^T \mathbf{D}
\bar{\mathbf{H}}\|_2$, we have $P^\star(\tilde{\bm{\theta}}) \le P$ (Section III.A, Eq. (25)). -/
theorem mrtOptimalPower_le_of_isMRTFeasible {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    {δ ξ P : ℝ} (H_bar : Matrix (N ⊕ N) (M ⊕ M) ℝ) (θ_tilde : N ⊕ N → ℝ)
    (hgap : 2 * δ * Real.sqrt (Fintype.card N) <
      ‖WithLp.toLp 2 (bpskEffectiveChannel H_bar θ_tilde)‖)
    (hfeas : IsMRTFeasible H_bar δ ξ P θ_tilde) :
    mrtOptimalPower δ ξ H_bar θ_tilde ≤ P := by
  rcases (isMRTFeasible_def ..).mp hfeas with ⟨hP, hineq, _⟩
  rw [mrtOptimalPower_def, div_le_iff₀ (sub_pos.mpr hgap)]
  have hmul := mul_le_mul_of_nonneg_right hineq hP.le
  have hdiv : ξ / P * P = ξ := div_mul_cancel₀ ξ hP.ne'
  nlinarith

/-- Equivalence of minimizing transmit power Eq. (24) and maximizing squared effective channel
gain Eq. (26): $P^\star(\tilde{\bm{\theta}})$ is antitone in
$\|\tilde{\bm{\theta}}^T \mathbf{D} \bar{\mathbf{H}}\|_2^2$ on the strictly feasible region. -/
theorem mrtOptimalPower_antitone_norm_sq {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    {δ ξ : ℝ} (hξ : 0 < ξ) (H_bar : Matrix (N ⊕ N) (M ⊕ M) ℝ)
    {θ₁ θ₂ : N ⊕ N → ℝ}
    (hgap₁ : 2 * δ * Real.sqrt (Fintype.card N) <
      ‖WithLp.toLp 2 (bpskEffectiveChannel H_bar θ₁)‖)
    (hle : ‖WithLp.toLp 2 (bpskEffectiveChannel H_bar θ₁)‖ ^ 2 ≤
      ‖WithLp.toLp 2 (bpskEffectiveChannel H_bar θ₂)‖ ^ 2) :
    mrtOptimalPower δ ξ H_bar θ₂ ≤ mrtOptimalPower δ ξ H_bar θ₁ := by
  have hnorm_le : ‖WithLp.toLp 2 (bpskEffectiveChannel H_bar θ₁)‖ ≤
      ‖WithLp.toLp 2 (bpskEffectiveChannel H_bar θ₂)‖ := by
    have h := Real.sqrt_le_sqrt hle
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at h
  have hsub_pos₁ : 0 < ‖WithLp.toLp 2 (bpskEffectiveChannel H_bar θ₁)‖ -
      2 * δ * Real.sqrt (Fintype.card N) := sub_pos.mpr hgap₁
  rw [mrtOptimalPower_def, mrtOptimalPower_def]
  exact div_le_div_of_nonneg_left hξ.le hsub_pos₁ (by linarith)

/-! ### 3. SDR Formulation (Section III.A, Problems (27)–(28)) -/

/-- SDR objective weight matrix $\mathbf{W} \triangleq
\mathbf{D} \bar{\mathbf{H}} \bar{\mathbf{H}}^T \mathbf{D}^T$
(Section III.A, Eq. (27a) and Appendix A, Eq. (66)). -/
def sdrWeightMat {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (H_bar : Matrix (N ⊕ N) (M ⊕ M) ℝ) : Matrix (N ⊕ N) (N ⊕ N) ℝ :=
  bpskD * H_bar * H_barᵀ * bpskDᵀ

theorem sdrWeightMat_def {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (H_bar : Matrix (N ⊕ N) (M ⊕ M) ℝ) :
    sdrWeightMat H_bar = bpskD * H_bar * H_barᵀ * bpskDᵀ := by
  rfl

/-- Trace lifting identity for the SDR objective:
$\mathrm{tr}(\mathbf{W} \tilde{\bm{\theta}} \tilde{\bm{\theta}}^T) =
\|\tilde{\bm{\theta}}^T \mathbf{D} \bar{\mathbf{H}}\|_2^2$ (Section III.A, Eq. (27a)). -/
theorem trace_sdrWeightMat_vecMulVec {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (H_bar : Matrix (N ⊕ N) (M ⊕ M) ℝ) (θ_tilde : N ⊕ N → ℝ) :
    Matrix.trace (sdrWeightMat H_bar * Matrix.vecMulVec θ_tilde θ_tilde) =
      ‖WithLp.toLp 2 (bpskEffectiveChannel H_bar θ_tilde)‖ ^ 2 := by
  rw [trace_mul_vecMulVec, sdrWeightMat_def, norm_toLp_sq_eq_dotProduct, bpskEffectiveChannel_def]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.dotProduct_mulVec,
    Matrix.mulVec_transpose, Matrix.mulVec_transpose]

/-- Explicit diagonal-sum formula for $\mathrm{tr}(\mathbf{B}_n^T \mathbf{B}_n \bm{\Theta})$. -/
theorem trace_modulusSelector_mul {N : Type*} [Fintype N] [DecidableEq N]
    (n : N) (Θ : Matrix (N ⊕ N) (N ⊕ N) ℝ) :
    Matrix.trace ((modulusSelector n)ᵀ * modulusSelector n * Θ) =
      Θ (Sum.inl n) (Sum.inl n) + Θ (Sum.inr n) (Sum.inr n) := by
  have hB : ∀ i j : N ⊕ N, ((modulusSelector n)ᵀ * modulusSelector n) i j =
      (if i = Sum.inl n then if j = Sum.inl n then 1 else 0 else 0) +
      (if i = Sum.inr n then if j = Sum.inr n then 1 else 0 else 0) := by
    intro i j
    rw [Matrix.mul_apply, Fintype.sum_sum_type, modulusSelector_def]
    simp [Matrix.transpose_apply, Matrix.of_apply]
    split_ifs <;> simp_all
  have hsum : ∀ p : N ⊕ N,
      (∑ x : N ⊕ N, ∑ y : N ⊕ N,
        (if x = p then if y = p then (1 : ℝ) else 0 else 0) * Θ y x) = Θ p p := by
    intro p
    simp
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, hB, add_mul, Finset.sum_add_distrib,
    hsum]

/-- Trace lifting identity for the unit-modulus constraint:
$\mathrm{tr}(\mathbf{B}_n^T \mathbf{B}_n \tilde{\bm{\theta}} \tilde{\bm{\theta}}^T) =
\|\mathbf{B}_n \tilde{\bm{\theta}}\|_2^2$ (Section III.A, Eq. (27b)). -/
theorem trace_modulusSelector_vecMulVec {N : Type*} [Fintype N] [DecidableEq N]
    (n : N) (θ_tilde : N ⊕ N → ℝ) :
    Matrix.trace ((modulusSelector n)ᵀ * modulusSelector n *
        Matrix.vecMulVec θ_tilde θ_tilde) =
      ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ ^ 2 := by
  rw [trace_modulusSelector_mul, norm_sq_modulusSelector_mulVec]
  simp [Matrix.vecMulVec_apply, sq]

/-- Feasibility predicate for the convex semidefinite relaxation Problem (28) (Section III.A). -/
def IsSDRFeasible {N : Type*} [Fintype N] [DecidableEq N]
    (Θ : Matrix (N ⊕ N) (N ⊕ N) ℝ) : Prop :=
  (∀ n : N, Matrix.trace ((modulusSelector n)ᵀ * modulusSelector n * Θ) = 1) ∧
    Θ.PosSemidef

theorem isSDRFeasible_def {N : Type*} [Fintype N] [DecidableEq N]
    (Θ : Matrix (N ⊕ N) (N ⊕ N) ℝ) :
    IsSDRFeasible Θ ↔
      (∀ n : N, Matrix.trace ((modulusSelector n)ᵀ * modulusSelector n * Θ) = 1) ∧
        Θ.PosSemidef :=
  Iff.rfl

/-- Feasibility predicate for the rank-one lifted Problem (27) (Section III.A). -/
def IsRankOneSDRFeasible {N : Type*} [Fintype N] [DecidableEq N]
    (Θ : Matrix (N ⊕ N) (N ⊕ N) ℝ) : Prop :=
  IsSDRFeasible Θ ∧ Θ.rank = 1

theorem isRankOneSDRFeasible_def {N : Type*} [Fintype N] [DecidableEq N]
    (Θ : Matrix (N ⊕ N) (N ⊕ N) ℝ) :
    IsRankOneSDRFeasible Θ ↔ IsSDRFeasible Θ ∧ Θ.rank = 1 :=
  Iff.rfl

private theorem posSemidef_vecMulVec_self {ι : Type*} [Finite ι] (v : ι → ℝ) :
    (Matrix.vecMulVec v v).PosSemidef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · rw [vecMulVec_mulVec, dotProduct_smul, smul_eq_mul, star_trivial, dotProduct_comm x v]
    exact mul_self_nonneg (dotProduct v x)

private theorem rank_vecMulVec_self_eq_one {ι : Type*} [Fintype ι]
    {v : ι → ℝ} (hv : v ≠ 0) :
    (Matrix.vecMulVec v v).rank = 1 := by
  classical
  have hle : (Matrix.vecMulVec v v).rank ≤ 1 := Matrix.rank_vecMulVec_le v v
  have hpos : 0 < (Matrix.vecMulVec v v).rank := by
    rw [Matrix.rank, Nat.pos_iff_ne_zero]
    intro hzero
    have hbot : LinearMap.range (Matrix.vecMulVec v v).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp hzero
    have hmem : (Matrix.vecMulVec v v).mulVec v ∈
        LinearMap.range (Matrix.vecMulVec v v).mulVecLin := ⟨v, rfl⟩
    rw [hbot, Submodule.mem_bot, vecMulVec_mulVec, smul_eq_zero] at hmem
    rcases hmem with hdot | hzero_v
    · have hnorm : ‖WithLp.toLp 2 v‖ ^ 2 = 0 := by rwa [norm_toLp_sq_eq_dotProduct]
      exact hv (congrArg WithLp.ofLp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)))
    · exact hv hzero_v
  omega

/-- Spectral outer-product decomposition of a real symmetric matrix via
`Matrix.IsHermitian.eigenvectorBasis`. -/
private theorem spectral_sum_vecMulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) :
    A = ∑ i : ι, hA.eigenvalues i •
      Matrix.vecMulVec (⇑(hA.eigenvectorBasis i)) (⇑(hA.eigenvectorBasis i)) := by
  let b := hA.eigenvectorBasis
  have hmul : ∀ j : ι,
      (∑ i : ι, hA.eigenvalues i • Matrix.vecMulVec (⇑(b i)) (⇑(b i))).mulVec (⇑(b j)) =
        A.mulVec (⇑(b j)) := by
    intro j
    rw [hA.mulVec_eigenvectorBasis j]
    simp only [Matrix.sum_mulVec, Matrix.smul_mulVec]
    have hterm : ∀ i : ι,
        (Matrix.vecMulVec (⇑(b i)) (⇑(b i))).mulVec (⇑(b j)) =
          (if i = j then (1 : ℝ) else 0) • (⇑(b i)) := by
      intro i
      rw [vecMulVec_mulVec]
      congr 1
      have hinner : @inner ℝ _ _ (b i) (b j) = dotProduct (⇑(b i)) (⇑(b j)) := by
        rw [PiLp.inner_apply]
        simp [dotProduct, mul_comm]
      rw [← hinner]
      by_cases hij : i = j
      · subst hij
        simp [b.orthonormal.1 i]
      · simp [hij, b.orthonormal.2 hij]
    simp_rw [hterm]
    simp [b]
  have hall : ∀ x : ι → ℝ,
      A.mulVec x =
        (∑ i : ι, hA.eigenvalues i • Matrix.vecMulVec (⇑(b i)) (⇑(b i))).mulVec x := by
    intro x
    let e : EuclideanSpace ℝ ι := WithLp.toLp 2 x
    have hx : x = ∑ j : ι, (b.repr e j) • (⇑(b j)) := by
      have hsum := b.sum_repr e
      have hof := congrArg WithLp.ofLp hsum
      simpa [e] using hof.symm
    conv_lhs => rw [hx]
    conv_rhs => rw [hx]
    simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
    exact Finset.sum_congr rfl (fun j _ ↦ congrArg (b.repr e j • ·) (hmul j).symm)
  exact Matrix.ext_of_mulVec_single fun j ↦ hall (Pi.single j 1)

/-- Forward equivalence between Problem (26) and Problem (27): lifting any unit-modulus vector
$\tilde{\bm{\theta}}$ via $\tilde{\bm{\Theta}} = \tilde{\bm{\theta}}\tilde{\bm{\theta}}^T$ yields
a rank-one feasible matrix for Problem (27). -/
theorem isRankOneSDRFeasible_vecMulVec {N : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    {θ_tilde : N ⊕ N → ℝ}
    (hθ : ∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ = 1) :
    IsRankOneSDRFeasible (Matrix.vecMulVec θ_tilde θ_tilde) := by
  refine ⟨⟨fun n ↦ ?_, posSemidef_vecMulVec_self θ_tilde⟩, ?_⟩
  · rw [trace_modulusSelector_vecMulVec, hθ n, one_pow]
  · refine rank_vecMulVec_self_eq_one ?_
    intro hzero
    obtain ⟨n₀⟩ := ‹Nonempty N›
    have h1 := hθ n₀
    rw [hzero, Matrix.mulVec_zero] at h1
    simp at h1

/-- Backward equivalence between Problem (27) and Problem (26): every rank-one SDR-feasible matrix
factors as $\tilde{\bm{\Theta}} = \tilde{\bm{\theta}}\tilde{\bm{\theta}}^T$ with
$\|\mathbf{B}_n \tilde{\bm{\theta}}\|_2 = 1$ for all $n$. -/
theorem exists_vecMulVec_of_isRankOneSDRFeasible {N : Type*} [Fintype N] [DecidableEq N]
    {Θ : Matrix (N ⊕ N) (N ⊕ N) ℝ} (hfeas : IsRankOneSDRFeasible Θ) :
    ∃ θ_tilde : N ⊕ N → ℝ,
      (∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ = 1) ∧
        Θ = Matrix.vecMulVec θ_tilde θ_tilde := by
  rcases (isRankOneSDRFeasible_def Θ).mp hfeas with ⟨⟨htr, hpsd⟩, hrank⟩
  have hH : Θ.IsHermitian := hpsd.isHermitian
  let b := hH.eigenvectorBasis
  let ev := hH.eigenvalues
  have hspec := spectral_sum_vecMulVec hH
  have hex : ∃ i₀ : N ⊕ N, ev i₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hΘ0 : Θ = 0 := by
      rw [hspec]
      exact Finset.sum_eq_zero (fun i _ ↦ by simp [ev, hall i])
    rw [hΘ0, Matrix.rank_zero] at hrank
    omega
  obtain ⟨i₀, hi₀⟩ := hex
  have huniq : ∀ i : N ⊕ N, i ≠ i₀ → ev i = 0 := by
    intro i hi
    by_contra hne
    have hmem : ∀ j : N ⊕ N, ev j ≠ 0 →
        (⇑(b j) : N ⊕ N → ℝ) ∈ LinearMap.range Θ.mulVecLin := by
      intro j hj
      refine ⟨(ev j)⁻¹ • (⇑(b j)), ?_⟩
      change Θ.mulVec ((ev j)⁻¹ • (⇑(b j))) = ⇑(b j)
      rw [Matrix.mulVec_smul, hH.mulVec_eigenvectorBasis j, smul_smul,
        inv_mul_cancel₀ hj, one_smul]
    have hlin : LinearIndependent ℝ ![⇑(b i₀), ⇑(b i)] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have heq : g 0 • (b i₀) + g 1 • (b i) = 0 := by
        apply WithLp.ofLp_injective 2
        simpa [Fin.sum_univ_two] using hg
      have h0 : g 0 = 0 := by
        have h := congrArg (fun x ↦ @inner ℝ _ _ (b i₀) x) heq
        simpa [inner_add_right, inner_smul_right, b.orthonormal.1 i₀,
          b.orthonormal.2 hi.symm] using h
      have h1 : g 1 = 0 := by
        have h := congrArg (fun x ↦ @inner ℝ _ _ (b i) x) heq
        simpa [inner_add_right, inner_smul_right, b.orthonormal.1 i,
          b.orthonormal.2 hi] using h
      intro k
      fin_cases k
      · exact h0
      · exact h1
    let v : Fin 2 → LinearMap.range Θ.mulVecLin :=
      ![⟨⇑(b i₀), hmem i₀ hi₀⟩, ⟨⇑(b i), hmem i hne⟩]
    have hlin' : LinearIndependent ℝ v := by
      refine LinearIndependent.of_comp (LinearMap.range Θ.mulVecLin).subtype ?_
      have hcomp : (LinearMap.range Θ.mulVecLin).subtype ∘ v = ![⇑(b i₀), ⇑(b i)] := by
        ext k j
        fin_cases k <;> rfl
      rwa [hcomp]
    have hcard : 2 ≤ Module.finrank ℝ (LinearMap.range Θ.mulVecLin) := by
      simpa using hlin'.fintype_card_le_finrank
    rw [Matrix.rank] at hrank
    omega
  have hΘ_eq : Θ = ev i₀ • Matrix.vecMulVec (⇑(b i₀)) (⇑(b i₀)) := by
    rw [hspec, Finset.sum_eq_single i₀]
    · intro i _ hi
      simp [ev, huniq i hi]
    · intro hmem
      exact absurd (Finset.mem_univ i₀) hmem
  have hnn : 0 ≤ ev i₀ := hpsd.eigenvalues_nonneg i₀
  let θ_tilde : N ⊕ N → ℝ := Real.sqrt (ev i₀) • (⇑(b i₀))
  have hfac : Θ = Matrix.vecMulVec θ_tilde θ_tilde := by
    rw [hΘ_eq]
    ext p q
    simp only [θ_tilde, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    have hsq : Real.sqrt (ev i₀) * Real.sqrt (ev i₀) = ev i₀ := Real.mul_self_sqrt hnn
    calc
      ev i₀ * (b i₀ p * b i₀ q) =
          (Real.sqrt (ev i₀) * Real.sqrt (ev i₀)) * (b i₀ p * b i₀ q) := by rw [hsq]
      _ = (Real.sqrt (ev i₀) * b i₀ p) * (Real.sqrt (ev i₀) * b i₀ q) := by ring
  refine ⟨θ_tilde, fun n ↦ ?_, hfac⟩
  have hsq : ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ ^ 2 = 1 := by
    rw [← trace_modulusSelector_vecMulVec, ← hfac, htr n]
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_one] at h

/-- Optimality predicate for the semidefinite relaxation Problem (28) (Section III.A). -/
def IsSDROptimal {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (H_bar : Matrix (N ⊕ N) (M ⊕ M) ℝ) (Θ : Matrix (N ⊕ N) (N ⊕ N) ℝ) : Prop :=
  IsSDRFeasible Θ ∧
    ∀ Θ' : Matrix (N ⊕ N) (N ⊕ N) ℝ, IsSDRFeasible Θ' →
      Matrix.trace (sdrWeightMat H_bar * Θ') ≤ Matrix.trace (sdrWeightMat H_bar * Θ)

theorem isSDROptimal_def {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (H_bar : Matrix (N ⊕ N) (M ⊕ M) ℝ) (Θ : Matrix (N ⊕ N) (N ⊕ N) ℝ) :
    IsSDROptimal H_bar Θ ↔
      IsSDRFeasible Θ ∧
        ∀ Θ' : Matrix (N ⊕ N) (N ⊕ N) ℝ, IsSDRFeasible Θ' →
          Matrix.trace (sdrWeightMat H_bar * Θ') ≤ Matrix.trace (sdrWeightMat H_bar * Θ) :=
  Iff.rfl

/-- Convexity of the SDR feasible set of Problem (28) (Section III.A). -/
theorem convex_isSDRFeasible {N : Type*} [Fintype N] [DecidableEq N] :
    Convex ℝ {Θ : Matrix (N ⊕ N) (N ⊕ N) ℝ | IsSDRFeasible Θ} := by
  intro Θ₁ h₁ Θ₂ h₂ a b ha hb hab
  rcases (isSDRFeasible_def Θ₁).mp h₁ with ⟨htr₁, hpsd₁⟩
  rcases (isSDRFeasible_def Θ₂).mp h₂ with ⟨htr₂, hpsd₂⟩
  refine ⟨fun n ↦ ?_, (hpsd₁.smul ha).add (hpsd₂.smul hb)⟩
  have ht1 := htr₁ n
  have ht2 := htr₂ n
  rw [trace_modulusSelector_mul] at ht1 ht2 ⊢
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  nlinarith

/-! ### 4. Appendix A and Unconditional Lemma 1 (Eqs. (64)–(69)) -/

/-- Block-matrix expansion of $\mathbf{W} = \mathbf{D} \bar{\mathbf{H}} \bar{\mathbf{H}}^T
\mathbf{D}^T$ for $\bar{\mathbf{H}} = \mathcal{T}(\hat{\mathbf{H}})$ with
$\mathbf{P} = \Re(\hat{\mathbf{H}})$ and $\mathbf{Q} = \Im(\hat{\mathbf{H}})$
(Appendix A, Eq. (66)). -/
theorem sdrWeightMat_realMat_eq_fromBlocks {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (H_hat : Matrix N M ℂ) :
    let P : Matrix N M ℝ := H_hat.map Complex.re
    let Q : Matrix N M ℝ := H_hat.map Complex.im
    sdrWeightMat (realMat H_hat) =
      (4 : ℝ) • Matrix.fromBlocks
        (P * Pᵀ + Q * Qᵀ) (Q * Pᵀ - P * Qᵀ)
        (P * Qᵀ - Q * Pᵀ) (P * Pᵀ + Q * Qᵀ) := by
  intro P Q
  rw [sdrWeightMat_def, bpskD_transpose, bpskD_eq_fromBlocks]
  have h1 : (realMat H_hat)ᵀ = Matrix.fromBlocks Pᵀ Qᵀ (-Qᵀ) Pᵀ := by
    rw [realMat_def, Matrix.fromBlocks_transpose]
    simp [P, Q, Matrix.transpose_neg]
  rw [h1, realMat_def]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  norm_num
  simp only [Matrix.fromBlocks_multiply, Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul,
    Matrix.mul_zero, Matrix.neg_mul, Matrix.mul_neg, neg_neg, neg_zero, add_zero, zero_add]
  congr 1
  all_goals
    ext i j
    simp only [P, Q, Matrix.add_apply, Matrix.sub_apply, Matrix.neg_apply]
    ring

/-- Symplectic $90^\circ$ rotation $\mathbf{x} = [\mathbf{x}_1^T, \mathbf{x}_2^T]^T \mapsto
[-\mathbf{x}_2^T, \mathbf{x}_1^T]^T$ (Section III.A, Eq. (30) and Appendix A). -/
def symplecticRot {N : Type*} (v : N ⊕ N → ℝ) : N ⊕ N → ℝ :=
  Sum.elim (fun n ↦ -v (Sum.inr n)) (fun n ↦ v (Sum.inl n))

theorem symplecticRot_def {N : Type*} (v : N ⊕ N → ℝ) :
    symplecticRot v = Sum.elim (fun n ↦ -v (Sum.inr n)) (fun n ↦ v (Sum.inl n)) := by
  rfl

@[simp, grind =]
theorem symplecticRot_inl {N : Type*} (v : N ⊕ N → ℝ) (n : N) :
    symplecticRot v (Sum.inl n) = -v (Sum.inr n) := by
  rfl

@[simp, grind =]
theorem symplecticRot_inr {N : Type*} (v : N ⊕ N → ℝ) (n : N) :
    symplecticRot v (Sum.inr n) = v (Sum.inl n) := by
  rfl

@[simp, grind =]
theorem symplecticRot_smul {N : Type*} (c : ℝ) (v : N ⊕ N → ℝ) :
    symplecticRot (c • v) = c • symplecticRot v := by
  ext (n | n) <;> simp

/-- Orthogonality of a vector and its symplectic rotation:
$\mathbf{v}^T \mathbf{J}\mathbf{v} = 0$. -/
@[simp, grind =]
theorem dotProduct_symplecticRot_self {N : Type*} [Fintype N] (v : N ⊕ N → ℝ) :
    dotProduct v (symplecticRot v) = 0 := by
  simp only [dotProduct, Fintype.sum_sum_type, symplecticRot_inl, symplecticRot_inr,
    ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero (fun n _ ↦ by ring)

/-- Norm preservation of the symplectic rotation:
$\|\mathbf{J}\mathbf{v}\|_2^2 = \|\mathbf{v}\|_2^2$. -/
@[simp, grind =]
theorem norm_sq_symplecticRot {N : Type*} [Fintype N] (v : N ⊕ N → ℝ) :
    ‖WithLp.toLp 2 (symplecticRot v)‖ ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 := by
  rw [norm_toLp_sq_eq_sum, norm_toLp_sq_eq_sum]
  simp only [Fintype.sum_sum_type, symplecticRot_inl, symplecticRot_inr, neg_sq]
  ring

/-- For any nonzero vector $\mathbf{v}$, the pair $(\mathbf{v}, \mathbf{J}\mathbf{v})$ is
linearly independent over $\mathbb{R}$ (Appendix A). -/
theorem linearIndependent_pair_symplecticRot {N : Type*}
    {v : N ⊕ N → ℝ} (hv : v ≠ 0) :
    LinearIndependent ℝ ![v, symplecticRot v] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hcomb : g 0 • v + g 1 • symplecticRot v = 0 := by
    simpa [Fin.sum_univ_two] using hg
  have hex : ∃ n : N, v (Sum.inl n) ^ 2 + v (Sum.inr n) ^ 2 ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hv
    ext (n | n)
    · have h := hall n
      simp only [Pi.zero_apply]
      nlinarith [sq_nonneg (v (Sum.inl n)), sq_nonneg (v (Sum.inr n))]
    · have h := hall n
      simp only [Pi.zero_apply]
      nlinarith [sq_nonneg (v (Sum.inl n)), sq_nonneg (v (Sum.inr n))]
  obtain ⟨n₀, hn₀⟩ := hex
  have h1 := congrFun hcomb (Sum.inl n₀)
  have h2 := congrFun hcomb (Sum.inr n₀)
  simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, symplecticRot_inl,
    symplecticRot_inr] at h1 h2
  have h0 : g 0 = 0 := by
    have hmul : (v (Sum.inl n₀) ^ 2 + v (Sum.inr n₀) ^ 2) * g 0 = 0 := by
      calc
        (v (Sum.inl n₀) ^ 2 + v (Sum.inr n₀) ^ 2) * g 0
          = v (Sum.inl n₀) * (g 0 * v (Sum.inl n₀) + g 1 * -v (Sum.inr n₀)) +
              v (Sum.inr n₀) * (g 0 * v (Sum.inr n₀) + g 1 * v (Sum.inl n₀)) := by ring
        _ = 0 := by rw [h1, h2]; ring
    exact (mul_eq_zero.mp hmul).resolve_left hn₀
  have h1' : g 1 = 0 := by
    have hmul : (v (Sum.inl n₀) ^ 2 + v (Sum.inr n₀) ^ 2) * g 1 = 0 := by
      calc
        (v (Sum.inl n₀) ^ 2 + v (Sum.inr n₀) ^ 2) * g 1
          = -v (Sum.inr n₀) * (g 0 * v (Sum.inl n₀) + g 1 * -v (Sum.inr n₀)) +
              v (Sum.inl n₀) * (g 0 * v (Sum.inr n₀) + g 1 * v (Sum.inl n₀)) := by ring
        _ = 0 := by rw [h1, h2]; ring
    exact (mul_eq_zero.mp hmul).resolve_left hn₀
  intro k
  fin_cases k
  · exact h0
  · exact h1'

/-- Quadratic-form invariance of $\mathbf{W} = \mathbf{D} \mathcal{T}(\hat{\mathbf{H}})
\mathcal{T}(\hat{\mathbf{H}})^T \mathbf{D}^T$ under the symplectic rotation
(Appendix A, Eq. (67)). -/
theorem trace_sdrWeightMat_vecMulVec_symplecticRot {N M : Type*} [Fintype N] [DecidableEq N]
    [Fintype M] (H_hat : Matrix N M ℂ) (v : N ⊕ N → ℝ) :
    Matrix.trace (sdrWeightMat (realMat H_hat) * Matrix.vecMulVec v v) =
      Matrix.trace (sdrWeightMat (realMat H_hat) *
        Matrix.vecMulVec (symplecticRot v) (symplecticRot v)) := by
  set P : Matrix N M ℝ := H_hat.map Complex.re
  set Q : Matrix N M ℝ := H_hat.map Complex.im
  set A : Matrix N N ℝ := P * Pᵀ + Q * Qᵀ
  set B : Matrix N N ℝ := Q * Pᵀ - P * Qᵀ
  have hW : sdrWeightMat (realMat H_hat) = (4 : ℝ) • Matrix.fromBlocks A B (-B) A := by
    have h := sdrWeightMat_realMat_eq_fromBlocks H_hat
    dsimp only at h
    rw [h]
    congr 2
    ext i j
    simp [P, Q, B]
  have hBskew : Bᵀ = -B := by
    rw [show B = Q * Pᵀ - P * Qᵀ from rfl, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]
    abel
  have hskew : ∀ x y : N → ℝ, dotProduct y (B.mulVec x) = -dotProduct x (B.mulVec y) := by
    intro x y
    rw [dotProduct_mulVec_transpose, hBskew, Matrix.neg_mulVec, dotProduct_neg]
  have htr : ∀ w : N ⊕ N → ℝ,
      Matrix.trace (sdrWeightMat (realMat H_hat) * Matrix.vecMulVec w w) =
        4 * (dotProduct (w ∘ Sum.inl) (A.mulVec (w ∘ Sum.inl)) +
          dotProduct (w ∘ Sum.inr) (A.mulVec (w ∘ Sum.inr)) +
          2 * dotProduct (w ∘ Sum.inl) (B.mulVec (w ∘ Sum.inr))) := by
    intro w
    rw [trace_mul_vecMulVec, hW, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    congr 1
    have hquad : dotProduct w ((Matrix.fromBlocks A B (-B) A).mulVec w) =
        dotProduct (w ∘ Sum.inl) (A.mulVec (w ∘ Sum.inl)) +
        dotProduct (w ∘ Sum.inl) (B.mulVec (w ∘ Sum.inr)) +
        dotProduct (w ∘ Sum.inr) ((-B).mulVec (w ∘ Sum.inl)) +
        dotProduct (w ∘ Sum.inr) (A.mulVec (w ∘ Sum.inr)) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Function.comp_apply, mul_add, Finset.sum_add_distrib]
      ring
    rw [hquad, Matrix.neg_mulVec, dotProduct_neg, hskew]
    ring
  rw [htr v, htr (symplecticRot v)]
  have hinl : symplecticRot v ∘ Sum.inl = -(v ∘ Sum.inr) := by
    ext n; simp
  have hinr : symplecticRot v ∘ Sum.inr = v ∘ Sum.inl := by
    ext n; simp
  rw [hinl, hinr, Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg,
    neg_dotProduct, hskew (v ∘ Sum.inl) (v ∘ Sum.inr)]
  ring

/-- Unit-modulus trace invariance under the symplectic rotation (Appendix A). -/
theorem trace_modulusSelector_vecMulVec_symplecticRot {N : Type*} [Fintype N] [DecidableEq N]
    (n : N) (v : N ⊕ N → ℝ) :
    Matrix.trace ((modulusSelector n)ᵀ * modulusSelector n *
        Matrix.vecMulVec (symplecticRot v) (symplecticRot v)) =
      Matrix.trace ((modulusSelector n)ᵀ * modulusSelector n *
        Matrix.vecMulVec v v) := by
  rw [trace_modulusSelector_mul, trace_modulusSelector_mul]
  simp only [Matrix.vecMulVec_apply, symplecticRot_inl, symplecticRot_inr]
  ring

/-- The scaled identity matrix $\frac{1}{2}\mathbf{I}_{2N}$ is always SDR-feasible
(Appendix A). -/
theorem isSDRFeasible_half_one {N : Type*} [Fintype N] [DecidableEq N] :
    IsSDRFeasible ((1 / 2 : ℝ) • (1 : Matrix (N ⊕ N) (N ⊕ N) ℝ)) := by
  refine ⟨fun n ↦ ?_, Matrix.PosSemidef.one.smul (by norm_num)⟩
  rw [trace_modulusSelector_mul]
  simp
  norm_num

/-- Compactness of the SDR feasible set of Problem (28) in the standard matrix topology
(Appendix A). -/
theorem isCompact_isSDRFeasible {N : Type*} [Fintype N] [DecidableEq N] :
    IsCompact {Θ : Matrix (N ⊕ N) (N ⊕ N) ℝ | IsSDRFeasible Θ} := by
  let S := {Θ : Matrix (N ⊕ N) (N ⊕ N) ℝ | IsSDRFeasible Θ}
  let K : Set (Matrix (N ⊕ N) (N ⊕ N) ℝ) :=
    Set.pi Set.univ (fun _ ↦ Set.pi Set.univ (fun _ ↦ Set.Icc (-1 : ℝ) 1))
  have hK : IsCompact K :=
    isCompact_univ_pi (fun _ ↦ isCompact_univ_pi (fun _ ↦ isCompact_Icc))
  have hsub : S ⊆ K := by
    intro Θ hΘ i _ j _
    rcases (isSDRFeasible_def Θ).mp hΘ with ⟨htr, hpsd⟩
    have hsymm : Θ j i = Θ i j := by
      have hH := congrFun (congrFun hpsd.isHermitian i) j
      simpa [Matrix.conjTranspose_apply] using hH
    have hdiag_nn : ∀ k : N ⊕ N, 0 ≤ Θ k k := by
      intro k
      have h := hpsd.dotProduct_mulVec_nonneg (Pi.single k 1)
      simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h
    have hdiag_le : ∀ k : N ⊕ N, Θ k k ≤ 1 := by
      rintro (n | n)
      · have h := htr n
        rw [trace_modulusSelector_mul] at h
        linarith [hdiag_nn (Sum.inr n)]
      · have h := htr n
        rw [trace_modulusSelector_mul] at h
        linarith [hdiag_nn (Sum.inl n)]
    have hquad_pair : ∀ s : ℝ, 0 ≤ Θ i i + s ^ 2 * Θ j j + 2 * s * Θ i j := by
      intro s
      have h := hpsd.dotProduct_mulVec_nonneg (Pi.single i 1 + s • Pi.single j 1)
      have hcalc : dotProduct (Pi.single i 1 + s • Pi.single j 1)
          (Θ.mulVec (Pi.single i 1 + s • Pi.single j 1)) =
          Θ i i + s ^ 2 * Θ j j + 2 * s * Θ i j := by
        simp only [dotProduct, Matrix.mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
          add_mul, mul_add, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte, hsymm]
        ring
      simpa [star_trivial, hcalc] using h
    have hplus := hquad_pair 1
    have hminus := hquad_pair (-1)
    exact ⟨by linarith [hdiag_le i, hdiag_le j], by linarith [hdiag_le i, hdiag_le j]⟩
  have hclosed : IsClosed S := by
    have hEq : S =
        (⋂ n : N, {Θ : Matrix (N ⊕ N) (N ⊕ N) ℝ |
          Θ (Sum.inl n) (Sum.inl n) + Θ (Sum.inr n) (Sum.inr n) = 1}) ∩
        (⋂ i : N ⊕ N, ⋂ j : N ⊕ N, {Θ : Matrix (N ⊕ N) (N ⊕ N) ℝ | Θ j i = Θ i j}) ∩
        (⋂ x : N ⊕ N → ℝ, {Θ : Matrix (N ⊕ N) (N ⊕ N) ℝ | 0 ≤ dotProduct x (Θ.mulVec x)}) := by
      ext Θ
      simp only [S, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, isSDRFeasible_def,
        trace_modulusSelector_mul, Matrix.posSemidef_iff_dotProduct_mulVec, star_trivial]
      have hH : Θ.IsHermitian ↔ ∀ i j : N ⊕ N, Θ j i = Θ i j := by
        constructor
        · intro h i j
          simpa [Matrix.conjTranspose_apply] using congrFun (congrFun h i) j
        · intro h
          ext i j
          simpa [Matrix.conjTranspose_apply] using h i j
      rw [hH]
      tauto
    rw [hEq]
    refine ((isClosed_iInter fun n ↦ ?_).inter
      (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_)).inter
      (isClosed_iInter fun x ↦ ?_)
    · exact isClosed_eq
        ((continuous_matrix_entry (Sum.inl n) (Sum.inl n)).add
          (continuous_matrix_entry (Sum.inr n) (Sum.inr n)))
        continuous_const
    · exact isClosed_eq (continuous_matrix_entry j i) (continuous_matrix_entry i j)
    · refine isClosed_le continuous_const ?_
      have hcont : Continuous (fun Θ : Matrix (N ⊕ N) (N ⊕ N) ℝ ↦
          ∑ i, x i * ∑ j, Θ i j * x j) :=
        continuous_finset_sum_real _ _ fun i _ ↦
          continuous_const.mul (continuous_finset_sum_real _ _ fun j _ ↦
            (continuous_matrix_entry i j).mul continuous_const)
      simpa [dotProduct, Matrix.mulVec] using hcont
  exact hK.of_isClosed_subset hclosed hsub

/-- Existence of an optimal solution to the SDR Problem (28) by Weierstrass's theorem
(Appendix A). -/
theorem exists_isSDROptimal {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (H_bar : Matrix (N ⊕ N) (M ⊕ M) ℝ) :
    ∃ Θ : Matrix (N ⊕ N) (N ⊕ N) ℝ, IsSDROptimal H_bar Θ := by
  have hne : ({Θ : Matrix (N ⊕ N) (N ⊕ N) ℝ | IsSDRFeasible Θ}).Nonempty :=
    ⟨(1 / 2 : ℝ) • 1, isSDRFeasible_half_one⟩
  have hcont : Continuous (fun Θ : Matrix (N ⊕ N) (N ⊕ N) ℝ ↦
      Matrix.trace (sdrWeightMat H_bar * Θ)) := by
    have h : (fun Θ : Matrix (N ⊕ N) (N ⊕ N) ℝ ↦ Matrix.trace (sdrWeightMat H_bar * Θ)) =
        fun Θ ↦ ∑ i, ∑ j, sdrWeightMat H_bar i j * Θ j i := by
      ext Θ
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    rw [h]
    exact continuous_finset_sum_real _ _ fun i _ ↦
      continuous_finset_sum_real _ _ fun j _ ↦
        continuous_const.mul (continuous_matrix_entry j i)
  obtain ⟨Θ, hΘ_mem, hΘ_max⟩ :=
    isCompact_isSDRFeasible.exists_isMaxOn hne hcont.continuousOn
  exact ⟨Θ, hΘ_mem, fun Θ' hΘ' ↦ hΘ_max hΘ'⟩

/-- **Lemma 1 (Part 1, unconditional)**: for any complex channel estimate
$\hat{\mathbf{H}} \in \mathbb{C}^{N \times M}$ with $N$ nonempty, the SDR Problem (28) admits
infinitely many optimal solutions (Section III.A, Lemma 1 and Appendix A, Eq. (69)). -/
theorem lemma1_infinite_optimal_sdr {N M : Type*} [Fintype N] [DecidableEq N] [Nonempty N]
    [Fintype M] (H_hat : Matrix N M ℂ) :
    {Θ : Matrix (N ⊕ N) (N ⊕ N) ℝ | IsSDROptimal (realMat H_hat) Θ}.Infinite := by
  obtain ⟨Θ_star, hopt⟩ := exists_isSDROptimal (realMat H_hat)
  rcases (isSDROptimal_def ..).mp hopt with ⟨⟨htr, hpsd⟩, hmax⟩
  have hH : Θ_star.IsHermitian := hpsd.isHermitian
  let b := hH.eigenvectorBasis
  let ev := hH.eigenvalues
  have hspec := spectral_sum_vecMulVec hH
  have htrace_eq : Θ_star.trace = Fintype.card N := by
    rw [Matrix.trace, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    have hsum : ∀ n : N, Θ_star (Sum.inl n) (Sum.inl n) + Θ_star (Sum.inr n) (Sum.inr n) = 1 :=
      fun n ↦ by simpa [trace_modulusSelector_mul] using htr n
    simp [Matrix.diag, hsum]
  have hex : ∃ i₀ : N ⊕ N, 0 < ev i₀ := by
    by_contra hall
    push Not at hall
    have hzero : ∀ i : N ⊕ N, ev i = 0 :=
      fun i ↦ le_antisymm (hall i) (hpsd.eigenvalues_nonneg i)
    have htr0 : Θ_star.trace = 0 := by
      rw [hH.trace_eq_sum_eigenvalues]
      exact Finset.sum_eq_zero (fun i _ ↦ by simp [ev, hzero i])
    rw [htrace_eq] at htr0
    have hcard : (0 : ℝ) < Fintype.card N := Nat.cast_pos.mpr Fintype.card_pos
    linarith
  obtain ⟨i₀, hi₀⟩ := hex
  let v₀ : N ⊕ N → ℝ := ⇑(b i₀)
  let w₀ : N ⊕ N → ℝ := symplecticRot v₀
  let f : ℝ → Matrix (N ⊕ N) (N ⊕ N) ℝ := fun α ↦
    Θ_star + (ev i₀ * (1 - α)) • (Matrix.vecMulVec w₀ w₀ - Matrix.vecMulVec v₀ v₀)
  have hf_opt : Set.MapsTo f (Set.Icc (0 : ℝ) 1)
      {Θ : Matrix (N ⊕ N) (N ⊕ N) ℝ | IsSDROptimal (realMat H_hat) Θ} := by
    intro α hα
    rcases hα with ⟨hα0, hα1⟩
    have hf_eq : f α =
        (ev i₀ * α) • Matrix.vecMulVec v₀ v₀ +
        (ev i₀ * (1 - α)) • Matrix.vecMulVec w₀ w₀ +
        ∑ i ∈ Finset.univ.erase i₀, ev i • Matrix.vecMulVec (⇑(b i)) (⇑(b i)) := by
      have hsplit : Θ_star = ev i₀ • Matrix.vecMulVec v₀ v₀ +
          ∑ i ∈ Finset.univ.erase i₀, ev i • Matrix.vecMulVec (⇑(b i)) (⇑(b i)) := by
        rw [hspec, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
      rw [show f α = Θ_star + (ev i₀ * (1 - α)) •
          (Matrix.vecMulVec w₀ w₀ - Matrix.vecMulVec v₀ v₀) from rfl, hsplit]
      ext p q
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have hpsd_f : (f α).PosSemidef := by
      rw [hf_eq]
      refine (((posSemidef_vecMulVec_self v₀).smul (mul_nonneg hi₀.le hα0)).add
        ((posSemidef_vecMulVec_self w₀).smul (mul_nonneg hi₀.le (sub_nonneg.mpr hα1)))).add ?_
      have hsum_psd : ∀ s : Finset (N ⊕ N),
          (∑ i ∈ s, ev i • Matrix.vecMulVec (⇑(b i)) (⇑(b i))).PosSemidef := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simpa using Matrix.PosSemidef.zero
        | cons a s ha ih =>
          rw [Finset.sum_cons]
          exact ((posSemidef_vecMulVec_self (⇑(b a))).smul (hpsd.eigenvalues_nonneg a)).add ih
      exact hsum_psd (Finset.univ.erase i₀)
    have htr_f : ∀ n : N, Matrix.trace ((modulusSelector n)ᵀ * modulusSelector n * f α) = 1 := by
      intro n
      have hdiff : Matrix.trace ((modulusSelector n)ᵀ * modulusSelector n *
          (Matrix.vecMulVec w₀ w₀ - Matrix.vecMulVec v₀ v₀)) = 0 := by
        rw [Matrix.mul_sub, Matrix.trace_sub, trace_modulusSelector_vecMulVec_symplecticRot,
          sub_self]
      change Matrix.trace ((modulusSelector n)ᵀ * modulusSelector n *
        (Θ_star + (ev i₀ * (1 - α)) • (Matrix.vecMulVec w₀ w₀ - Matrix.vecMulVec v₀ v₀))) = 1
      rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, hdiff,
        smul_zero, add_zero, htr n]
    have hobj_f : Matrix.trace (sdrWeightMat (realMat H_hat) * f α) =
        Matrix.trace (sdrWeightMat (realMat H_hat) * Θ_star) := by
      have hdiff : Matrix.trace (sdrWeightMat (realMat H_hat) *
          (Matrix.vecMulVec w₀ w₀ - Matrix.vecMulVec v₀ v₀)) = 0 := by
        rw [Matrix.mul_sub, Matrix.trace_sub,
          ← trace_sdrWeightMat_vecMulVec_symplecticRot H_hat v₀, sub_self]
      change Matrix.trace (sdrWeightMat (realMat H_hat) *
        (Θ_star + (ev i₀ * (1 - α)) • (Matrix.vecMulVec w₀ w₀ - Matrix.vecMulVec v₀ v₀))) = _
      rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, hdiff,
        smul_zero, add_zero]
    exact ⟨⟨htr_f, hpsd_f⟩, fun Θ' hΘ' ↦ hobj_f ▸ hmax Θ' hΘ'⟩
  have hf_inj : Set.InjOn f (Set.Icc (0 : ℝ) 1) := by
    intro α₁ _ α₂ _ hfeq
    have hdot_v₀ : dotProduct v₀ v₀ = 1 := by
      have h := b.orthonormal.1 i₀
      have hsq : ‖b i₀‖ ^ 2 = 1 := by rw [h, one_pow]
      have hnorm : ‖WithLp.toLp 2 v₀‖ ^ 2 = ‖b i₀‖ ^ 2 := rfl
      rw [← norm_toLp_sq_eq_dotProduct, hnorm, hsq]
    have hquad : ∀ α : ℝ, dotProduct v₀ ((f α).mulVec v₀) =
        dotProduct v₀ (Θ_star.mulVec v₀) - ev i₀ * (1 - α) := by
      intro α
      have horth : dotProduct w₀ v₀ = 0 := by
        rw [dotProduct_comm, dotProduct_symplecticRot_self]
      change dotProduct v₀ ((Θ_star + (ev i₀ * (1 - α)) •
        (Matrix.vecMulVec w₀ w₀ - Matrix.vecMulVec v₀ v₀)).mulVec v₀) = _
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec, vecMulVec_mulVec,
        vecMulVec_mulVec, horth, hdot_v₀, zero_smul, one_smul, zero_sub,
        dotProduct_add, dotProduct_smul, dotProduct_neg, hdot_v₀, smul_eq_mul]
      ring
    have hval := congrArg (fun M : Matrix (N ⊕ N) (N ⊕ N) ℝ ↦ dotProduct v₀ (M.mulVec v₀)) hfeq
    rw [hquad α₁, hquad α₂] at hval
    have hsub : ev i₀ * (α₁ - α₂) = 0 := by linarith
    have := (mul_eq_zero.mp hsub).resolve_left hi₀.ne'
    linarith
  exact (Set.Icc_infinite zero_lt_one).image hf_inj |>.mono (Set.image_subset_iff.mpr hf_opt)

/-- **Lemma 1 (Part 2, faithful rank reduction)**: if an optimal SDR solution
$\tilde{\bm{\Theta}}^\star$ admits a symplectic eigenvector pair
$(\tilde{\bm{\theta}}_1^\star, \mathbf{J}\tilde{\bm{\theta}}_1^\star)$ with strictly positive
eigenvalues $\mu_1, \mu_2 > 0$, then there exists an optimal SDR solution
$\tilde{\bm{\Theta}}_{\mathrm{red}}$ whose canonical `Matrix.rank` is strictly smaller by $1$
(Section III.A, Lemma 1 and Appendix A). -/
theorem lemma1_sdr_rank_reduction {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (H_hat : Matrix N M ℂ) {Θ_star : Matrix (N ⊕ N) (N ⊕ N) ℝ}
    (hopt : IsSDROptimal (realMat H_hat) Θ_star)
    {θ₁ : N ⊕ N → ℝ} (hθ₁ : θ₁ ≠ 0) {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (heig₁ : Θ_star.mulVec θ₁ = μ₁ • θ₁)
    (heig₂ : Θ_star.mulVec (symplecticRot θ₁) = μ₂ • symplecticRot θ₁) :
    ∃ Θ_red : Matrix (N ⊕ N) (N ⊕ N) ℝ,
      IsSDROptimal (realMat H_hat) Θ_red ∧ Θ_red.rank + 1 = Θ_star.rank := by
  rcases (isSDROptimal_def ..).mp hopt with ⟨⟨htr, hpsd⟩, hmax⟩
  have hnorm_pos : 0 < ‖WithLp.toLp 2 θ₁‖ := norm_toLp_pos_of_ne_zero hθ₁
  let c : ℝ := ‖WithLp.toLp 2 θ₁‖⁻¹
  let u₁ : N ⊕ N → ℝ := c • θ₁
  let u₂ : N ⊕ N → ℝ := symplecticRot u₁
  have hu₁_norm : dotProduct u₁ u₁ = 1 := by
    rw [← norm_toLp_sq_eq_dotProduct]
    simp only [u₁, c, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hnorm_pos), inv_mul_cancel₀ hnorm_pos.ne', one_pow]
  have hu₂_norm : dotProduct u₂ u₂ = 1 := by
    rw [← norm_toLp_sq_eq_dotProduct, norm_sq_symplecticRot, norm_toLp_sq_eq_dotProduct, hu₁_norm]
  have hu₁₂ : dotProduct u₁ u₂ = 0 := dotProduct_symplecticRot_self u₁
  have hu₂₁ : dotProduct u₂ u₁ = 0 := by rw [dotProduct_comm, hu₁₂]
  have hu₂_ne : u₂ ≠ 0 := by
    intro h0
    rw [h0, dotProduct_zero] at hu₂_norm
    norm_num at hu₂_norm
  have heig_u₁ : Θ_star.mulVec u₁ = μ₁ • u₁ := by
    dsimp only [u₁]
    rw [Matrix.mulVec_smul, heig₁, smul_comm]
  have heig_u₂ : Θ_star.mulVec u₂ = μ₂ • u₂ := by
    dsimp only [u₂, u₁]
    rw [symplecticRot_smul, Matrix.mulVec_smul, heig₂, smul_comm]
  have hsymm : Θ_starᵀ = Θ_star := by
    ext i j
    have hH := congrFun (congrFun hpsd.isHermitian i) j
    simpa [Matrix.conjTranspose_apply] using hH
  let Θ_red : Matrix (N ⊕ N) (N ⊕ N) ℝ :=
    Θ_star + μ₂ • (Matrix.vecMulVec u₁ u₁ - Matrix.vecMulVec u₂ u₂)
  have hquad_decomp : ∀ x : N ⊕ N → ℝ,
      let c₁ := dotProduct u₁ x
      let c₂ := dotProduct u₂ x
      let y := x - c₁ • u₁ - c₂ • u₂
      dotProduct x (Θ_red.mulVec x) =
        dotProduct y (Θ_star.mulVec y) + (μ₁ + μ₂) * c₁ ^ 2 := by
    intro x c₁ c₂ y
    have hy1 : dotProduct u₁ y = 0 := by
      simp [y, c₁, c₂, dotProduct_sub, dotProduct_smul, hu₁_norm, hu₁₂]
    have hy2 : dotProduct u₂ y = 0 := by
      simp [y, c₁, c₂, dotProduct_sub, dotProduct_smul, hu₂_norm, hu₂₁]
    have hx_eq : x = y + c₁ • u₁ + c₂ • u₂ := by
      dsimp only [y]
      abel
    have hΘy1 : dotProduct u₁ (Θ_star.mulVec y) = 0 := by
      rw [dotProduct_mulVec_transpose, hsymm, heig_u₁, dotProduct_smul, smul_eq_mul,
        dotProduct_comm, hy1, mul_zero]
    have hΘy2 : dotProduct u₂ (Θ_star.mulVec y) = 0 := by
      rw [dotProduct_mulVec_transpose, hsymm, heig_u₂, dotProduct_smul, smul_eq_mul,
        dotProduct_comm, hy2, mul_zero]
    have hstar_x : Θ_star.mulVec x =
        Θ_star.mulVec y + (c₁ * μ₁) • u₁ + (c₂ * μ₂) • u₂ := by
      conv_lhs => rw [hx_eq]
      rw [Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul Θ_star c₁ u₁,
        Matrix.mulVec_smul Θ_star c₂ u₂, heig_u₁, heig_u₂, smul_smul c₁ μ₁ u₁,
        smul_smul c₂ μ₂ u₂]
    have hdot_star : dotProduct x (Θ_star.mulVec x) =
        dotProduct y (Θ_star.mulVec y) + μ₁ * c₁ ^ 2 + μ₂ * c₂ ^ 2 := by
      rw [hstar_x]
      conv_lhs => rw [hx_eq]
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        hu₁_norm, hu₂_norm, hu₁₂, hu₂₁, hy1, hy2, hΘy1, hΘy2, dotProduct_comm y u₁,
        dotProduct_comm y u₂]
      ring
    have hdot_red : dotProduct x (Θ_red.mulVec x) =
        dotProduct x (Θ_star.mulVec x) + μ₂ * (c₁ ^ 2 - c₂ ^ 2) := by
      simp only [Θ_red, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
        vecMulVec_mulVec, dotProduct_add, dotProduct_smul, dotProduct_sub, smul_eq_mul,
        dotProduct_comm x u₁, dotProduct_comm x u₂]
      dsimp only [c₁, c₂]
      ring
    rw [hdot_red, hdot_star]
    ring
  have hpsd_red : Θ_red.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · ext i j
      simp only [Θ_red, Matrix.conjTranspose_apply, star_trivial, Matrix.add_apply,
        Matrix.smul_apply, Matrix.sub_apply, Matrix.vecMulVec_apply, smul_eq_mul]
      have h := congrFun (congrFun hsymm i) j
      simp only [Matrix.transpose_apply] at h
      rw [h]
      ring
    · rw [star_trivial, hquad_decomp x]
      have hnn1 : 0 ≤ dotProduct (x - dotProduct u₁ x • u₁ - dotProduct u₂ x • u₂)
          (Θ_star.mulVec (x - dotProduct u₁ x • u₁ - dotProduct u₂ x • u₂)) := by
        simpa [star_trivial] using
          hpsd.dotProduct_mulVec_nonneg (x - dotProduct u₁ x • u₁ - dotProduct u₂ x • u₂)
      have hnn2 : 0 ≤ (μ₁ + μ₂) * (dotProduct u₁ x) ^ 2 := by positivity
      linarith
  have htr_red : ∀ n : N, Matrix.trace ((modulusSelector n)ᵀ * modulusSelector n * Θ_red) = 1 := by
    intro n
    have hdiff : Matrix.trace ((modulusSelector n)ᵀ * modulusSelector n *
        (Matrix.vecMulVec u₁ u₁ - Matrix.vecMulVec u₂ u₂)) = 0 := by
      rw [Matrix.mul_sub, Matrix.trace_sub, trace_modulusSelector_vecMulVec_symplecticRot,
        sub_self]
    simp only [Θ_red, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul,
      hdiff, smul_zero, add_zero, htr n]
  have hobj_red : Matrix.trace (sdrWeightMat (realMat H_hat) * Θ_red) =
      Matrix.trace (sdrWeightMat (realMat H_hat) * Θ_star) := by
    have hdiff : Matrix.trace (sdrWeightMat (realMat H_hat) *
        (Matrix.vecMulVec u₁ u₁ - Matrix.vecMulVec u₂ u₂)) = 0 := by
      rw [Matrix.mul_sub, Matrix.trace_sub,
        trace_sdrWeightMat_vecMulVec_symplecticRot H_hat u₁, sub_self]
    simp only [Θ_red, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul,
      hdiff, smul_zero, add_zero]
  have hopt_red : IsSDROptimal (realMat H_hat) Θ_red :=
    ⟨⟨htr_red, hpsd_red⟩, fun Θ' hΘ' ↦ hobj_red ▸ hmax Θ' hΘ'⟩
  have hker_eq : LinearMap.ker Θ_red.mulVecLin =
      LinearMap.ker Θ_star.mulVecLin ⊔ Submodule.span ℝ {u₂} := by
    apply le_antisymm
    · intro x hx
      rw [LinearMap.mem_ker] at hx
      change Θ_red.mulVec x = 0 at hx
      have hq : dotProduct x (Θ_red.mulVec x) = 0 := by rw [hx, dotProduct_zero]
      rw [hquad_decomp x] at hq
      set c₁ := dotProduct u₁ x
      set c₂ := dotProduct u₂ x
      set y := x - c₁ • u₁ - c₂ • u₂
      have hnn1 : 0 ≤ dotProduct y (Θ_star.mulVec y) := by
        simpa [star_trivial] using hpsd.dotProduct_mulVec_nonneg y
      have hnn2 : 0 ≤ (μ₁ + μ₂) * c₁ ^ 2 := by positivity
      have hc1_sq : (μ₁ + μ₂) * c₁ ^ 2 = 0 := by linarith
      have hc1 : c₁ = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp hc1_sq).resolve_left (by linarith))
      have hy_quad : dotProduct y (Θ_star.mulVec y) = 0 := by linarith
      have hy_ker : y ∈ LinearMap.ker Θ_star.mulVecLin := by
        rw [LinearMap.mem_ker]
        exact hpsd.dotProduct_mulVec_zero_iff.mp (by simpa [star_trivial] using hy_quad)
      have hx_mem : x = y + c₂ • u₂ := by simp [y, hc1]
      rw [hx_mem]
      exact Submodule.add_mem_sup hy_ker (Submodule.smul_mem _ c₂ (Submodule.subset_span rfl))
    · refine sup_le ?_ ?_
      · intro z hz
        rw [LinearMap.mem_ker] at hz ⊢
        change Θ_star.mulVec z = 0 at hz
        have hz1 : dotProduct u₁ z = 0 := by
          have h : μ₁ * dotProduct u₁ z = 0 := by
            calc
              μ₁ * dotProduct u₁ z = dotProduct (Θ_star.mulVec u₁) z := by
                rw [heig_u₁, smul_dotProduct μ₁ u₁ z, smul_eq_mul]
              _ = dotProduct u₁ (Θ_star.mulVec z) := by
                rw [dotProduct_comm, dotProduct_mulVec_transpose, hsymm, dotProduct_comm]
              _ = 0 := by rw [hz, dotProduct_zero]
          exact (mul_eq_zero.mp h).resolve_left hμ₁.ne'
        have hz2 : dotProduct u₂ z = 0 := by
          have h : μ₂ * dotProduct u₂ z = 0 := by
            calc
              μ₂ * dotProduct u₂ z = dotProduct (Θ_star.mulVec u₂) z := by
                rw [heig_u₂, smul_dotProduct μ₂ u₂ z, smul_eq_mul]
              _ = dotProduct u₂ (Θ_star.mulVec z) := by
                rw [dotProduct_comm, dotProduct_mulVec_transpose, hsymm, dotProduct_comm]
              _ = 0 := by rw [hz, dotProduct_zero]
          exact (mul_eq_zero.mp h).resolve_left hμ₂.ne'
        change Θ_red.mulVec z = 0
        simp [Θ_red, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
          vecMulVec_mulVec, hz, hz1, hz2]
      · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
        change Θ_red.mulVec u₂ = 0
        simp [Θ_red, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.sub_mulVec,
          vecMulVec_mulVec, heig_u₂, hu₁₂, hu₂_norm]
  have hdisj : Disjoint (LinearMap.ker Θ_star.mulVecLin) (Submodule.span ℝ {u₂}) := by
    rw [Submodule.disjoint_def]
    intro w hw_ker hw_span
    rw [Submodule.mem_span_singleton] at hw_span
    rcases hw_span with ⟨a, rfl⟩
    rw [LinearMap.mem_ker] at hw_ker
    change Θ_star.mulVec (a • u₂) = 0 at hw_ker
    rw [Matrix.mulVec_smul, heig_u₂, smul_smul, smul_eq_zero] at hw_ker
    have ha : a = 0 := (mul_eq_zero.mp (hw_ker.resolve_right hu₂_ne)).resolve_right hμ₂.ne'
    simp [ha]
  have hker_dim : Module.finrank ℝ (LinearMap.ker Θ_red.mulVecLin) =
      Module.finrank ℝ (LinearMap.ker Θ_star.mulVecLin) + 1 := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq
      (LinearMap.ker Θ_star.mulVecLin) (Submodule.span ℝ {u₂})
    rw [hdisj.eq_bot, finrank_bot, add_zero, ← hker_eq, finrank_span_singleton hu₂_ne] at hsup
    exact hsup
  have hrn_red := LinearMap.finrank_range_add_finrank_ker Θ_red.mulVecLin
  have hrn_star := LinearMap.finrank_range_add_finrank_ker Θ_star.mulVecLin
  refine ⟨Θ_red, hopt_red, ?_⟩
  rw [Matrix.rank, Matrix.rank]
  omega

/-- **Section III.C Corollary (rank-two recovery)**: if an optimal SDR solution has rank $2$ and
satisfies the symplectic eigenvector-pair hypothesis of Lemma 1, then a rank-one optimal solution
$\tilde{\bm{\theta}}\tilde{\bm{\theta}}^T$ (hence a global optimum of Problem (26)) can be
recovered directly without Gaussian randomization (Section III.C). -/
theorem lemma1_rank_two_recovery {N M : Type*} [Fintype N] [DecidableEq N] [Fintype M]
    (H_hat : Matrix N M ℂ) {Θ_star : Matrix (N ⊕ N) (N ⊕ N) ℝ}
    (hopt : IsSDROptimal (realMat H_hat) Θ_star) (hrank2 : Θ_star.rank = 2)
    {θ₁ : N ⊕ N → ℝ} (hθ₁ : θ₁ ≠ 0) {μ₁ μ₂ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (heig₁ : Θ_star.mulVec θ₁ = μ₁ • θ₁)
    (heig₂ : Θ_star.mulVec (symplecticRot θ₁) = μ₂ • symplecticRot θ₁) :
    ∃ θ_tilde : N ⊕ N → ℝ,
      (∀ n : N, ‖WithLp.toLp 2 ((modulusSelector n).mulVec θ_tilde)‖ = 1) ∧
        IsSDROptimal (realMat H_hat) (Matrix.vecMulVec θ_tilde θ_tilde) := by
  obtain ⟨Θ_red, hopt_red, hrank_red⟩ :=
    lemma1_sdr_rank_reduction H_hat hopt hθ₁ hμ₁ hμ₂ heig₁ heig₂
  have hrank1 : Θ_red.rank = 1 := by omega
  obtain ⟨θ_tilde, hθ, hfac⟩ :=
    exists_vecMulVec_of_isRankOneSDRFeasible ⟨hopt_red.1, hrank1⟩
  exact ⟨θ_tilde, hθ, hfac ▸ hopt_red⟩

end Papers.arxiv_2108_13782
