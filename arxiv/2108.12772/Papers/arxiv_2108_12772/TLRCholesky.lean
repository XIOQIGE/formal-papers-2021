module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hasnaa Alzahrani, George Turkiyyah, Omar Knio, David Keyes, "Space-Fractional Diffusion with
Variable Order and Diffusivity: Discretization and Direct Solution Strategies", arXiv:2108.12772,
https://arxiv.org/abs/2108.12772. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.Matrix.Cholesky
public import PaperLib.NumericalAnalysis.Approximation.TensorChebyshev
public import PaperLib.NumericalAnalysis.Approximation.TensorChebyshevKernel
public import PaperLib.NumericalAnalysis.LinearAlgebra.BlockCholesky
public import Papers.arxiv_2108_12772.Formulation
public import Papers.arxiv_2108_12772.Window
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tile Low-Rank (TLR) Representation, Left-Looking Block Cholesky, and Numerical Convergence

Formalization of Sections 5 and 6 of Alzahrani, Turkiyyah, Knio, and Keyes (`arXiv:2108.12772`):

1. **Admissible Low-Rank Kernel Approximation (``)**:
   Geometric $\eta$-admissibility of cluster bounding boxes, specialization of multivariate
   tensor-product Chebyshev interpolation bounds to the symmetric singularity order
   $\sigma = n + 2\beta$ and non-symmetric singularity order $\sigma = n + 1 + \beta$, block rank
   bound $k \le d^n$, exponential rate $q = 4\eta / (4\eta + 1) < 1$, and Frobenius block
   approximation bounds for the discretized variable-diffusivity kernel.
2. **Tile Low-Rank (TLR) Format, Storage Complexity, and KD-Tree Clustering**:
   Explicit `TLRMatrix nb m k` container storing dense $m \times m$ diagonal tiles and
   rank-at-most-$k$ off-diagonal factors $U_{ij} V_{ij}^{\mathsf{T}}$, global Frobenius error
   bound $\|A - A_{\mathrm{TLR}}\|_F \le \sqrt{n_b(n_b - 1)}\,\varepsilon$, asymptotic
   $O(k N^{1.5})$ storage complexity when $m = n_b = \sqrt{N}$ (with the $N = 512^2$,
   $n_b = 256$, $m = 1024$ benchmark witness), and recursive power-of-two KD-tree cluster
   splitting with uniform leaf tile sizes up to the final padded tile.
3. **SPD Discretized Operator and Left-Looking Block Cholesky (``)**:
   Strict diagonal dominance proof that the symmetric discretized nonlocal diffusion operator
   $A = B + D + C$ (interior off-diagonal kernel matrix $B$, exterior Dirichlet volume-constraint
   diagonal $D$, and symmetric positive semi-definite singularity-correction stencil $C$) is
   symmetric positive definite (`Matrix.PosDef`), positive definiteness of all diagonal tiles,
   exact left-looking block Cholesky factorization (`Algorithm 1`), low-rank Schur update
   factorization identity (`eq. (45)`), and $O(k N^2)$ arithmetic operation count.
4. **Empirical Convergence Order and End-to-End 2D Benchmark (``)**:
   Two-grid error-ratio convergence order $p = \log(\|e^h\| / \|e^{h/2}\|) / \log 2$ and
   integrated 2D variable-coefficient benchmark theorem combining `kappa2DExample`,
   `beta2DExample`, admissible low-rank compression, SPD assembly, and exact left-looking
   Cholesky factorization.

## Main declarations

* `Papers.arxiv_2108_12772.chebyshevDecayRate`,
  `Papers.arxiv_2108_12772.symmSingularityOrder`,
  `Papers.arxiv_2108_12772.nonSymmSingularityOrder`,
  `Papers.arxiv_2108_12772.exists_symmKernel_chebyshev_bound`,
  `Papers.arxiv_2108_12772.exists_nonSymmKernel_chebyshev_bound`,
  `Papers.arxiv_2108_12772.chebyshevFactorRank_eq`,
  `Papers.arxiv_2108_12772.frobenius_norm_symmConstOrderBlock_sub_le`.
* `Papers.arxiv_2108_12772.TLRMatrix`,
  `Papers.arxiv_2108_12772.TLRMatrix.tile`,
  `Papers.arxiv_2108_12772.TLRMatrix.toMatrix`,
  `Papers.arxiv_2108_12772.frobenius_norm_sub_tlrMatrix_le`,
  `Papers.arxiv_2108_12772.tlrStorageWords`,
  `Papers.arxiv_2108_12772.tlrStorageWords_square_le`,
  `Papers.arxiv_2108_12772.tlrStorage_section6_witness`,
  `Papers.arxiv_2108_12772.kdLeftSize`,
  `Papers.arxiv_2108_12772.kdRightSize`,
  `Papers.arxiv_2108_12772.kdTreeLeafSizes`.
* `Papers.arxiv_2108_12772.posDef_of_isSymm_strictDiagDom`,
  `Papers.arxiv_2108_12772.discreteOffDiagB`,
  `Papers.arxiv_2108_12772.discreteDirichletD`,
  `Papers.arxiv_2108_12772.discreteNonlocalOp`,
  `Papers.arxiv_2108_12772.posDef_discreteNonlocalOp`,
  `Papers.arxiv_2108_12772.posDef_tile_diag`,
  `Papers.arxiv_2108_12772.tlrLeftLookingUpdate_eq`,
  `Papers.arxiv_2108_12772.tlrCholeskyOps`,
  `Papers.arxiv_2108_12772.tlrCholeskyOps_square_eq`.
* `Papers.arxiv_2108_12772.convergenceOrder`,
  `Papers.arxiv_2108_12772.two_rpow_convergenceOrder`,
  `Papers.arxiv_2108_12772.convergenceOrder_power_law`,
  `Papers.arxiv_2108_12772.section6_2D_benchmark_pipeline`.

## Source correspondence

* ``, ``, ``, ``:
  `isAdmissibleBoxes_of_diam_le_mul_boxDist`, `chebyshevDecayRate`, `symmSingularityOrder`,
  `nonSymmSingularityOrder`, `exists_symmKernel_chebyshev_bound`,
  `exists_nonSymmKernel_chebyshev_bound`, `chebyshevFactorRank_eq`,
  `frobenius_norm_symmConstOrderBlock_sub_le`, `TLRMatrix`, `frobenius_norm_sub_tlrMatrix_le`,
  `tlrStorageWords`, `tlrStorageWords_square_le`, `kdLeftSize`, `kdRightSize`, `kdTreeLeafSizes`.
* ``, ``, ``:
  `posDef_of_isSymm_strictDiagDom`, `discreteOffDiagB`, `discreteDirichletD`,
  `discreteNonlocalOp`, `posDef_discreteNonlocalOp`, `posDef_tile_diag`,
  `tlrLeftLookingUpdate_eq`, `tlrCholeskyOps`, `tlrCholeskyOps_square_eq`.
* ``:
  `tlrStorage_section6_witness`, `convergenceOrder`, `two_rpow_convergenceOrder`,
  `convergenceOrder_power_law`, `convergenceOrder_first_order`,
  `section6_2D_benchmark_pipeline`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2108_12772

/-! ### 1. Geometric Admissibility, Singularity Orders, and Exponential Kernel Decay -/

section AdmissibleKernelApproximation

/-- Geometric $\eta$-admissibility of axis-aligned cluster bounding boxes `Bt` and `Bs` with
positive separation distance $\mathrm{dist}(B_t, B_s) > 0$. -/
theorem isAdmissibleBoxes_of_diam_le_mul_boxDist {n : ℕ}
    (Bt Bs : NumericalAnalysis.AxisBox n) (η : ℝ)
    (hdist : 0 < NumericalAnalysis.boxDist Bt.toSet Bs.toSet)
    (hdiam : max (Metric.diam Bt.toSet) (Metric.diam Bs.toSet) ≤
      η * NumericalAnalysis.boxDist Bt.toSet Bs.toSet) :
    NumericalAnalysis.IsAdmissibleBoxes Bt Bs η :=
  ⟨hdist, hdiam⟩

/-- Exponential Chebyshev convergence ratio $q(\eta) = \frac{4\eta}{4\eta + 1}$. -/
noncomputable def chebyshevDecayRate (η : ℝ) : ℝ :=
  (4 * η) / (4 * η + 1)

/-- Definitional unfolding of `chebyshevDecayRate`. -/
theorem chebyshevDecayRate_def (η : ℝ) :
    chebyshevDecayRate η = (4 * η) / (4 * η + 1) :=
  rfl

/-- Strict positivity of `chebyshevDecayRate η` for $\eta > 0$. -/
theorem chebyshevDecayRate_pos {η : ℝ} (hη : 0 < η) :
    0 < chebyshevDecayRate η := by
  rw [chebyshevDecayRate_def]
  positivity

/-- Strict contraction property $q(\eta) < 1$ for $\eta > 0$. -/
theorem chebyshevDecayRate_lt_one {η : ℝ} (hη : 0 < η) :
    chebyshevDecayRate η < 1 := by
  rw [chebyshevDecayRate_def, div_lt_one (by linarith)]
  linarith

/-- Singularity order $\sigma_{\mathrm{sym}}(n, \beta) = n + 2\beta$ of the symmetric
space-fractional diffusion kernel. -/
def symmSingularityOrder (n : ℕ) (β : ℝ) : ℝ :=
  (n : ℝ) + 2 * β

/-- Definitional unfolding of `symmSingularityOrder`. -/
theorem symmSingularityOrder_def (n : ℕ) (β : ℝ) :
    symmSingularityOrder n β = (n : ℝ) + 2 * β :=
  rfl

/-- Strict positivity of `symmSingularityOrder n β` when $\beta > 0$. -/
theorem symmSingularityOrder_pos {n : ℕ} {β : ℝ} (hβ : 0 < β) :
    0 < symmSingularityOrder n β := by
  rw [symmSingularityOrder_def]
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

/-- Singularity order $\sigma_{\mathrm{nonsym}}(n, \beta) = n + 1 + \beta$ of the non-symmetric
space-fractional diffusion kernel. -/
def nonSymmSingularityOrder (n : ℕ) (β : ℝ) : ℝ :=
  (n : ℝ) + 1 + β

/-- Definitional unfolding of `nonSymmSingularityOrder`. -/
theorem nonSymmSingularityOrder_def (n : ℕ) (β : ℝ) :
    nonSymmSingularityOrder n β = (n : ℝ) + 1 + β :=
  rfl

/-- Strict positivity of `nonSymmSingularityOrder n β` when $\beta > 0$. -/
theorem nonSymmSingularityOrder_pos {n : ℕ} {β : ℝ} (hβ : 0 < β) :
    0 < nonSymmSingularityOrder n β := by
  rw [nonSymmSingularityOrder_def]
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

/-- **Symmetric Kernel Pointwise Chebyshev Approximation Bound**: for $n \ge 1$, $\beta > 0$, and
$\eta > 0$, the tensor-product Chebyshev interpolant of order $d \ge 1$ approximates the symmetric
power kernel $\|y - x\|^{-(n + 2\beta)}$ on any $\eta$-admissible box pair $(B_t, B_s)$ with
exponential error $O(q(\eta)^d / \mathrm{dist}(B_t, B_s)^{n + 2\beta})$. -/
theorem exists_symmKernel_chebyshev_bound {n : ℕ} (hn : 1 ≤ n) {β η : ℝ}
    (hβ : 0 < β) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Bt Bs : NumericalAnalysis.AxisBox n),
        NumericalAnalysis.IsAdmissibleBoxes Bt Bs η →
        ∀ (d : ℕ) (hd : 1 ≤ d),
          ∀ x ∈ Bt.toSet, ∀ y ∈ Bs.toSet,
            |‖y - x‖ ^ (-symmSingularityOrder n β) -
                NumericalAnalysis.tensorChebyshevKernelInterp Bt d hd
                  (fun a b ↦ ‖b - a‖ ^ (-symmSingularityOrder n β)) x y| ≤
              (C / NumericalAnalysis.boxDist Bt.toSet Bs.toSet ^ symmSingularityOrder n β) *
                chebyshevDecayRate η ^ d :=
  NumericalAnalysis.exists_tensorChebyshev_rpow_kernel_bound
    hn (symmSingularityOrder_pos hβ) hη

/-- **Non-Symmetric Kernel Pointwise Chebyshev Approximation Bound**: for $n \ge 1$, $\beta > 0$,
and $\eta > 0$, the tensor-product Chebyshev interpolant of order $d \ge 1$ approximates the
non-symmetric power kernel $\|y - x\|^{-(n + 1 + \beta)}$ on any $\eta$-admissible box pair
$(B_t, B_s)$ with exponential error $O(q(\eta)^d / \mathrm{dist}(B_t, B_s)^{n + 1 + \beta})$. -/
theorem exists_nonSymmKernel_chebyshev_bound {n : ℕ} (hn : 1 ≤ n) {β η : ℝ}
    (hβ : 0 < β) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Bt Bs : NumericalAnalysis.AxisBox n),
        NumericalAnalysis.IsAdmissibleBoxes Bt Bs η →
        ∀ (d : ℕ) (hd : 1 ≤ d),
          ∀ x ∈ Bt.toSet, ∀ y ∈ Bs.toSet,
            |‖y - x‖ ^ (-nonSymmSingularityOrder n β) -
                NumericalAnalysis.tensorChebyshevKernelInterp Bt d hd
                  (fun a b ↦ ‖b - a‖ ^ (-nonSymmSingularityOrder n β)) x y| ≤
              (C / NumericalAnalysis.boxDist Bt.toSet Bs.toSet ^ nonSymmSingularityOrder n β) *
                chebyshevDecayRate η ^ d :=
  NumericalAnalysis.exists_tensorChebyshev_rpow_kernel_bound
    hn (nonSymmSingularityOrder_pos hβ) hη

/-- Dimension $k = d^n$ of the tensor-product Chebyshev low-rank factor space
`Fin n → Fin d`. -/
theorem chebyshevFactorRank_eq (n d : ℕ) :
    Fintype.card (Fin n → Fin d) = d ^ n := by
  simp

/-- Weighted constant-order symmetric kernel block
$A_{ij} = w_{\mathrm{vol}}\,\gamma_{\kappa, \beta_0}(x_i, y_j)$ on separated clusters
coincides entrywise with `NumericalAnalysis.rpowKernelBlock` with separable diffusivity weights
$\alpha_i = w_{\mathrm{vol}}\sqrt{\kappa(x_i)}$ and $\tilde{\beta}_j = \sqrt{\kappa(y_j)}$. -/
theorem symmConstOrderBlock_eq_rpowKernelBlock {n m_t m_s : ℕ} (wVol β₀ : ℝ)
    (κ : EuclideanSpace ℝ (Fin n) → ℝ)
    (hκ : ∀ z, 0 ≤ κ z)
    (x : Fin m_t → EuclideanSpace ℝ (Fin n))
    (y : Fin m_s → EuclideanSpace ℝ (Fin n)) :
    (Matrix.of fun i j ↦ wVol * varOrderKernel κ (fun _ ↦ β₀) (x i) (y j)) =
      NumericalAnalysis.rpowKernelBlock (symmSingularityOrder n β₀) x y
        (fun i ↦ wVol * Real.sqrt (κ (x i))) (fun j ↦ Real.sqrt (κ (y j))) := by
  ext i j
  simp only [Matrix.of_apply, varOrderKernel_def, geoMeanDiffusivity_eq_mul_sqrt hκ,
    NumericalAnalysis.rpowKernelBlock_apply, symmSingularityOrder_def]
  have hexp : (n : ℝ) + β₀ + β₀ = (n : ℝ) + 2 * β₀ := by ring
  rw [hexp, Real.rpow_neg (norm_nonneg _), div_eq_mul_inv]
  ring

/-- **Frobenius Block Error Theorem for Discretized Variable-Diffusivity Fractional Kernel**:
on any $\eta$-admissible pair of bounding boxes $(B_t, B_s)$ in $\mathbb{R}^n$ ($n \ge 1$), the
discretized symmetric kernel tile $A_{ts}$ of size $m_t \times m_s$ admits an explicit rank-$d^n$
Chebyshev factorization $U_{ts} V_{ts}^{\mathsf{T}}$ whose Frobenius error decays exponentially in
the Chebyshev degree $d$ as $O(q(\eta)^d / \mathrm{dist}(B_t, B_s)^{n + 2\beta_0})$. -/
theorem frobenius_norm_symmConstOrderBlock_sub_le {n m_t m_s : ℕ} (hn : 1 ≤ n)
    {β₀ η wVol : ℝ} (hβ₀ : 0 < β₀) (hη : 0 < η)
    {κ : EuclideanSpace ℝ (Fin n) → ℝ} (hκ : ∀ z, 0 ≤ κ z) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (Bt Bs : NumericalAnalysis.AxisBox n),
        NumericalAnalysis.IsAdmissibleBoxes Bt Bs η →
        ∀ (d : ℕ) (hd : 1 ≤ d)
          (x : Fin m_t → EuclideanSpace ℝ (Fin n)) (_ : ∀ i, x i ∈ Bt.toSet)
          (y : Fin m_s → EuclideanSpace ℝ (Fin n)) (_ : ∀ j, y j ∈ Bs.toSet),
          let α : Fin m_t → ℝ := fun i ↦ wVol * Real.sqrt (κ (x i))
          let βw : Fin m_s → ℝ := fun j ↦ Real.sqrt (κ (y j))
          let U := NumericalAnalysis.rpowKernelLeftFactor Bt d hd x α
          let V := NumericalAnalysis.rpowKernelRightFactor Bt d hd
            (symmSingularityOrder n β₀) y βw
          ‖(Matrix.of fun i j ↦ wVol * varOrderKernel κ (fun _ ↦ β₀) (x i) (y j)) - U * Vᵀ‖ ≤
            Real.sqrt (∑ i : Fin m_t, (α i) ^ 2) * Real.sqrt (∑ j : Fin m_s, (βw j) ^ 2) *
              (C / NumericalAnalysis.boxDist Bt.toSet Bs.toSet ^ symmSingularityOrder n β₀) *
              chebyshevDecayRate η ^ d := by
  obtain ⟨C, hC_pos, hker⟩ := exists_symmKernel_chebyshev_bound hn hβ₀ hη
  refine ⟨C, hC_pos, fun Bt Bs hadm d hd x hx y hy ↦ ?_⟩
  dsimp only
  rw [symmConstOrderBlock_eq_rpowKernelBlock wVol β₀ κ hκ x y]
  exact NumericalAnalysis.frobenius_norm_rpow_kernelBlock_sub_le
    hC_pos.le hη hadm (fun d' hd' a ha b hb ↦ hker Bt Bs hadm d' hd' a ha b hb)
    d hd x hx y hy _ _

end AdmissibleKernelApproximation

/-! ### 2. Tile Low-Rank (TLR) Format, Storage Complexity, and KD-Tree Clustering -/

section TLRRepresentation

/-- Tile Low-Rank (TLR) matrix representation of an $(n_b m) \times (n_b m)$ matrix partitioned
into $n_b \times n_b$ uniform tiles of size $m \times m$: diagonal tiles $A_{ii}$ are stored
densely, while every off-diagonal tile $A_{ij}$ ($i \neq j$) is stored in rank-at-most-$k$
factored form $U_{ij} V_{ij}^{\mathsf{T}}$. -/
@[ext]
structure TLRMatrix (nb m k : ℕ) where
  /-- Dense $m \times m$ diagonal tiles $A_{ii}$. -/
  diagTiles : Fin nb → Matrix (Fin m) (Fin m) ℝ
  /-- Left $m \times k$ low-rank factors $U_{ij}$ for off-diagonal tiles. -/
  leftFactors : Fin nb → Fin nb → Matrix (Fin m) (Fin k) ℝ
  /-- Right $m \times k$ low-rank factors $V_{ij}$ for off-diagonal tiles. -/
  rightFactors : Fin nb → Fin nb → Matrix (Fin m) (Fin k) ℝ

namespace TLRMatrix

variable {nb m k : ℕ}

/-- The $(i, j)$-th $m \times m$ tile of a `TLRMatrix`: dense `diagTiles i` on the diagonal
and `leftFactors i j * (rightFactors i j)ᵀ` off the diagonal. -/
def tile (T : TLRMatrix nb m k) (i j : Fin nb) : Matrix (Fin m) (Fin m) ℝ :=
  if i = j then T.diagTiles i else T.leftFactors i j * (T.rightFactors i j)ᵀ

/-- Definitional unfolding of `TLRMatrix.tile`. -/
theorem tile_def (T : TLRMatrix nb m k) (i j : Fin nb) :
    T.tile i j = if i = j then T.diagTiles i else T.leftFactors i j * (T.rightFactors i j)ᵀ :=
  rfl

/-- Diagonal tiles of `T : TLRMatrix nb m k` equal `T.diagTiles i`. -/
@[simp, grind =]
theorem tile_self (T : TLRMatrix nb m k) (i : Fin nb) :
    T.tile i i = T.diagTiles i := by
  simp [tile_def]

/-- Off-diagonal tiles of `T : TLRMatrix nb m k` equal
`T.leftFactors i j * (T.rightFactors i j)ᵀ`. -/
@[simp, grind =]
theorem tile_of_ne (T : TLRMatrix nb m k) {i j : Fin nb} (hij : i ≠ j) :
    T.tile i j = T.leftFactors i j * (T.rightFactors i j)ᵀ := by
  simp [tile_def, hij]

/-- Assemble the dense $(n_b m) \times (n_b m)$ matrix represented by `T : TLRMatrix nb m k`. -/
def toMatrix (T : TLRMatrix nb m k) : Matrix (Fin nb × Fin m) (Fin nb × Fin m) ℝ :=
  Matrix.ofTiles T.tile

/-- Definitional unfolding of `TLRMatrix.toMatrix`. -/
theorem toMatrix_def (T : TLRMatrix nb m k) :
    T.toMatrix = Matrix.ofTiles T.tile :=
  rfl

/-- Extracting the $(i, j)$-th tile of `T.toMatrix` recovers `T.tile i j`. -/
@[simp, grind =]
theorem tile_toMatrix (T : TLRMatrix nb m k) (i j : Fin nb) :
    T.toMatrix.tile i j = T.tile i j := by
  rw [toMatrix_def, Matrix.tile_ofTiles]

/-- Entrywise evaluation of `T.toMatrix`. -/
@[simp, grind =]
theorem toMatrix_apply (T : TLRMatrix nb m k) (p q : Fin nb × Fin m) :
    T.toMatrix p q = T.tile p.1 q.1 p.2 q.2 :=
  rfl

end TLRMatrix

/-- Frobenius norm squared of a block-indexed matrix equals the sum of squared Frobenius norms of
its $n_b \times n_b$ tiles. -/
theorem frobenius_norm_sq_eq_sum_tile_norm_sq {nb m : ℕ}
    (M : Matrix (Fin nb × Fin m) (Fin nb × Fin m) ℝ) :
    ‖M‖ ^ 2 = ∑ i : Fin nb, ∑ j : Fin nb, ‖M.tile i j‖ ^ 2 := by
  have htile_sq : ∀ i j : Fin nb,
      ‖M.tile i j‖ ^ 2 = ∑ r : Fin m, ∑ c : Fin m, (M (i, r) (j, c)) ^ 2 := by
    intro i j
    rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Real.rpow_two, Real.norm_eq_abs, sq_abs, Matrix.tile_apply]
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp_rw [htile_sq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Real.rpow_two, Real.norm_eq_abs, sq_abs]

/-- **Global TLR Frobenius Approximation Bound**: if a TLR matrix `T` matches the diagonal tiles
of `A` exactly and approximates every off-diagonal tile $A_{ij}$ ($i \neq j$) within Frobenius
tolerance $\varepsilon \ge 0$, then $\|A - T\|_F \le \sqrt{n_b(n_b - 1)}\,\varepsilon$. -/
theorem frobenius_norm_sub_tlrMatrix_le {nb m k : ℕ}
    (A : Matrix (Fin nb × Fin m) (Fin nb × Fin m) ℝ)
    (T : TLRMatrix nb m k) {ε : ℝ} (hε : 0 ≤ ε)
    (hdiag : ∀ i : Fin nb, T.diagTiles i = A.tile i i)
    (hoff : ∀ i j : Fin nb, i ≠ j →
      ‖A.tile i j - T.leftFactors i j * (T.rightFactors i j)ᵀ‖ ≤ ε) :
    ‖A - T.toMatrix‖ ≤ Real.sqrt ((nb * (nb - 1) : ℕ) : ℝ) * ε := by
  have hsq : ‖A - T.toMatrix‖ ^ 2 ≤ ((nb * (nb - 1) : ℕ) : ℝ) * ε ^ 2 := by
    rw [frobenius_norm_sq_eq_sum_tile_norm_sq]
    have hrow : ∀ i : Fin nb,
        ∑ j : Fin nb, ‖(A - T.toMatrix).tile i j‖ ^ 2 ≤ ((nb - 1 : ℕ) : ℝ) * ε ^ 2 := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hdiag_zero : ‖(A - T.toMatrix).tile i i‖ ^ 2 = 0 := by
        rw [Matrix.tile_sub, TLRMatrix.tile_toMatrix, TLRMatrix.tile_self, hdiag i, sub_self,
          norm_zero, sq, zero_mul]
      rw [hdiag_zero, zero_add]
      calc
        ∑ j ∈ Finset.univ.erase i, ‖(A - T.toMatrix).tile i j‖ ^ 2
          ≤ ∑ _j ∈ Finset.univ.erase i, ε ^ 2 := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
              rw [Matrix.tile_sub, TLRMatrix.tile_toMatrix, TLRMatrix.tile_of_ne T hij]
              exact pow_le_pow_left₀ (norm_nonneg _) (hoff i j hij) 2
        _ = ((nb - 1 : ℕ) : ℝ) * ε ^ 2 := by
              rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc
      ∑ i : Fin nb, ∑ j : Fin nb, ‖(A - T.toMatrix).tile i j‖ ^ 2
        ≤ ∑ _i : Fin nb, ((nb - 1 : ℕ) : ℝ) * ε ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hrow i
      _ = ((nb * (nb - 1) : ℕ) : ℝ) * ε ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              Nat.cast_mul, mul_assoc]
  calc
    ‖A - T.toMatrix‖ = Real.sqrt (‖A - T.toMatrix‖ ^ 2) :=
        (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (((nb * (nb - 1) : ℕ) : ℝ) * ε ^ 2) :=
        Real.sqrt_le_sqrt hsq
    _ = Real.sqrt ((nb * (nb - 1) : ℕ) : ℝ) * ε := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hε]

/-- Corollary bounding the global TLR Frobenius approximation error by $n_b\,\varepsilon$. -/
theorem frobenius_norm_sub_tlrMatrix_le_mul {nb m k : ℕ}
    (A : Matrix (Fin nb × Fin m) (Fin nb × Fin m) ℝ)
    (T : TLRMatrix nb m k) {ε : ℝ} (hε : 0 ≤ ε)
    (hdiag : ∀ i : Fin nb, T.diagTiles i = A.tile i i)
    (hoff : ∀ i j : Fin nb, i ≠ j →
      ‖A.tile i j - T.leftFactors i j * (T.rightFactors i j)ᵀ‖ ≤ ε) :
    ‖A - T.toMatrix‖ ≤ (nb : ℝ) * ε := by
  have hle : ((nb * (nb - 1) : ℕ) : ℝ) ≤ (nb : ℝ) ^ 2 := by
    exact_mod_cast calc
      nb * (nb - 1) ≤ nb * nb := Nat.mul_le_mul_left nb (Nat.sub_le nb 1)
      _ = nb ^ 2 := (sq nb).symm
  have hsqrt : Real.sqrt ((nb * (nb - 1) : ℕ) : ℝ) ≤ (nb : ℝ) := by
    calc
      Real.sqrt ((nb * (nb - 1) : ℕ) : ℝ) ≤ Real.sqrt ((nb : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt hle
      _ = (nb : ℝ) := Real.sqrt_sq (Nat.cast_nonneg nb)
  exact (frobenius_norm_sub_tlrMatrix_le A T hε hdiag hoff).trans
    (mul_le_mul_of_nonneg_right hsqrt hε)

/-- Floating-point word storage footprint $n_b m^2 + n_b(n_b - 1)(2 m k)$ of `TLRMatrix nb m k`:
$n_b$ dense $m \times m$ diagonal blocks plus $n_b(n_b - 1)$ off-diagonal rank-$k$ factor pairs
$(U_{ij}, V_{ij})$ of size $m \times k$ each. -/
def tlrStorageWords (nb m k : ℕ) : ℕ :=
  nb * m ^ 2 + nb * (nb - 1) * (2 * m * k)

/-- Definitional unfolding of `tlrStorageWords`. -/
theorem tlrStorageWords_def (nb m k : ℕ) :
    tlrStorageWords nb m k = nb * m ^ 2 + nb * (nb - 1) * (2 * m * k) :=
  rfl

/-- Upper bound `tlrStorageWords nb m k ≤ nb * m ^ 2 + 2 * k * nb ^ 2 * m`. -/
theorem tlrStorageWords_le (nb m k : ℕ) :
    tlrStorageWords nb m k ≤ nb * m ^ 2 + 2 * k * nb ^ 2 * m := by
  rw [tlrStorageWords_def]
  have h1 : nb * (nb - 1) ≤ nb ^ 2 := by
    calc
      nb * (nb - 1) ≤ nb * nb := Nat.mul_le_mul_left nb (Nat.sub_le nb 1)
      _ = nb ^ 2 := (sq nb).symm
  have h2 : nb * (nb - 1) * (2 * m * k) ≤ nb ^ 2 * (2 * m * k) :=
    Nat.mul_le_mul_right _ h1
  have h3 : nb ^ 2 * (2 * m * k) = 2 * k * nb ^ 2 * m := by ring
  omega

/-- **$O(k N^{1.5})$ TLR Storage Complexity**: when $n_b = m$ and $N = m^2$ (so $m = \sqrt{N}$),
the TLR storage footprint is bounded by $(2k + 1) N m = (2k + 1) N^{1.5}$, compared to $N^2$
words for dense storage. -/
theorem tlrStorageWords_square_le (m k : ℕ) :
    tlrStorageWords m m k ≤ (2 * k + 1) * (m ^ 2) * m := by
  calc
    tlrStorageWords m m k ≤ m * m ^ 2 + 2 * k * m ^ 2 * m := tlrStorageWords_le m m k
    _ = (2 * k + 1) * (m ^ 2) * m := by ring

/-- Concrete Section 6.2 memory witness (`N = 512^2 = 262,144`, `nb = 256` tiles of size
`m = 1024`, average rank `k ≤ 10`): dense storage requires `262,144^2` double-precision words
(`> 500 GB`), diagonal tiles require `256 × 1024^2` words (`2 GiB`), and total TLR storage for
`k = 10` is `1,605,369,856` words (`< 13 GB`), over $42\times$ smaller than dense storage. -/
theorem tlrStorage_section6_witness :
    let N := 512 ^ 2
    let nb := 256
    let m := 1024
    N = nb * m ∧
      nb * m ^ 2 * 8 = 2 * 1024 ^ 3 ∧
      tlrStorageWords nb m 10 = 1605369856 ∧
      tlrStorageWords nb m 10 * 42 < N ^ 2 ∧
      500 * 10 ^ 9 < N ^ 2 * 8 := by
  dsimp
  norm_num [tlrStorageWords_def]

/-- Ceiling number of tiles of size $m$ needed to cover `totalPoints` grid points. -/
def numTiles (totalPoints m : ℕ) : ℕ :=
  (totalPoints + m - 1) / m

/-- Left child cluster size in the recursive KD-tree geometric partitioning (`vcfd.tex` lines
628–630): half the smallest power of two covering `numTiles totalPoints m` multiplied by the
tile size $m$, i.e., $2^{\lfloor \log_2(\lceil N / m \rceil - 1) \rfloor} m$ whenever
$m < \mathrm{totalPoints}$. -/
def kdLeftSize (totalPoints m : ℕ) : ℕ :=
  if m < totalPoints then 2 ^ Nat.log2 (numTiles totalPoints m - 1) * m else totalPoints

/-- Right child cluster size in the recursive KD-tree geometric partitioning. -/
def kdRightSize (totalPoints m : ℕ) : ℕ :=
  totalPoints - kdLeftSize totalPoints m

private lemma numTiles_ge_two {totalPoints m : ℕ} (hm : 0 < m) (hlt : m < totalPoints) :
    2 ≤ numTiles totalPoints m := by
  rw [numTiles, Nat.le_div_iff_mul_le hm]
  omega

private lemma numTiles_sub_one_mul_lt {totalPoints m : ℕ} (hm : 0 < m) (hlt : m < totalPoints) :
    (numTiles totalPoints m - 1) * m < totalPoints := by
  have h2 : 2 ≤ numTiles totalPoints m := numTiles_ge_two hm hlt
  have hdiv : numTiles totalPoints m * m ≤ totalPoints + m - 1 :=
    Nat.div_mul_le_self (totalPoints + m - 1) m
  have hsub : (numTiles totalPoints m - 1) * m + m = numTiles totalPoints m * m := by
    cases h : numTiles totalPoints m with
    | zero => omega
    | succ c => simp [Nat.succ_mul]
  omega

/-- Positivity of `kdLeftSize` when $0 < m < \mathrm{totalPoints}$. -/
theorem kdLeftSize_pos {totalPoints m : ℕ} (hm : 0 < m) (hlt : m < totalPoints) :
    0 < kdLeftSize totalPoints m := by
  simp only [kdLeftSize, hlt, ↓reduceIte]
  exact Nat.mul_pos (Nat.two_pow_pos _) hm

/-- Strict progress `kdLeftSize totalPoints m < totalPoints` when $0 < m < \mathrm{totalPoints}$. -/
theorem kdLeftSize_lt {totalPoints m : ℕ} (hm : 0 < m) (hlt : m < totalPoints) :
    kdLeftSize totalPoints m < totalPoints := by
  simp only [kdLeftSize, hlt, ↓reduceIte]
  have h2 : 2 ≤ numTiles totalPoints m := numTiles_ge_two hm hlt
  have hpow_le : 2 ^ Nat.log2 (numTiles totalPoints m - 1) ≤ numTiles totalPoints m - 1 :=
    Nat.log2_self_le (by omega)
  have hmul : 2 ^ Nat.log2 (numTiles totalPoints m - 1) * m ≤
      (numTiles totalPoints m - 1) * m :=
    Nat.mul_le_mul_right m hpow_le
  exact lt_of_le_of_lt hmul (numTiles_sub_one_mul_lt hm hlt)

/-- Partition conservation:
`kdLeftSize totalPoints m + kdRightSize totalPoints m = totalPoints`. -/
theorem kdLeftSize_add_kdRightSize (totalPoints m : ℕ) :
    kdLeftSize totalPoints m + kdRightSize totalPoints m = totalPoints := by
  unfold kdRightSize
  by_cases hm : m = 0
  · subst hm
    simp only [kdLeftSize]
    split_ifs <;> omega
  · by_cases hlt : m < totalPoints
    · have hle : kdLeftSize totalPoints m ≤ totalPoints :=
        (kdLeftSize_lt (Nat.pos_of_ne_zero hm) hlt).le
      omega
    · simp [kdLeftSize, hlt]

/-- Strict progress `kdRightSize totalPoints m < totalPoints` when
$0 < m < \mathrm{totalPoints}$. -/
theorem kdRightSize_lt {totalPoints m : ℕ} (hm : 0 < m) (hlt : m < totalPoints) :
    kdRightSize totalPoints m < totalPoints := by
  have hsum := kdLeftSize_add_kdRightSize totalPoints m
  have hpos := kdLeftSize_pos hm hlt
  omega

/-- Positivity of `kdRightSize` when $0 < m < \mathrm{totalPoints}$. -/
theorem kdRightSize_pos {totalPoints m : ℕ} (hm : 0 < m) (hlt : m < totalPoints) :
    0 < kdRightSize totalPoints m := by
  have hsum := kdLeftSize_add_kdRightSize totalPoints m
  have hlt' := kdLeftSize_lt hm hlt
  omega

/-- Every nontrivial left child cluster size ($m < \mathrm{totalPoints}$) is divisible by the
tile size $m$. -/
theorem kdLeftSize_dvd_tileSize {totalPoints m : ℕ} (hlt : m < totalPoints) :
    m ∣ kdLeftSize totalPoints m := by
  simp only [kdLeftSize, hlt, ↓reduceIte]
  exact dvd_mul_left m _

/-- Recursive list of leaf cluster sizes generated by the KD-tree power-of-two splitting rule
until every cluster has size $\le m$. -/
def kdTreeLeafSizes (totalPoints m : ℕ) : List ℕ :=
  if hm : m = 0 then [totalPoints]
  else if hlt : m < totalPoints then
    have _h1 : kdLeftSize totalPoints m < totalPoints :=
      kdLeftSize_lt (Nat.pos_of_ne_zero hm) hlt
    have _h2 : kdRightSize totalPoints m < totalPoints :=
      kdRightSize_lt (Nat.pos_of_ne_zero hm) hlt
    kdTreeLeafSizes (kdLeftSize totalPoints m) m ++
      kdTreeLeafSizes (kdRightSize totalPoints m) m
  else [totalPoints]
termination_by totalPoints

private theorem kdTreeLeafSizes_of_gt {totalPoints m : ℕ} (hm : 0 < m) (hlt : m < totalPoints) :
    kdTreeLeafSizes totalPoints m =
      kdTreeLeafSizes (kdLeftSize totalPoints m) m ++
        kdTreeLeafSizes (kdRightSize totalPoints m) m := by
  rw [kdTreeLeafSizes]
  simp [hm.ne', hlt]

private theorem kdTreeLeafSizes_of_le {totalPoints m : ℕ} (hm : 0 < m) (hle : totalPoints ≤ m) :
    kdTreeLeafSizes totalPoints m = [totalPoints] := by
  rw [kdTreeLeafSizes]
  simp [hm.ne', not_lt.mpr hle]

/-- Every KD-tree leaf decomposition is nonempty. -/
theorem kdTreeLeafSizes_ne_nil (totalPoints m : ℕ) :
    kdTreeLeafSizes totalPoints m ≠ [] := by
  induction totalPoints using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hm : m = 0
    · rw [kdTreeLeafSizes]; simp [hm]
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
      by_cases hlt : m < n
      · rw [kdTreeLeafSizes_of_gt hm_pos hlt]
        exact List.append_ne_nil_of_left_ne_nil
          (ih _ (kdLeftSize_lt hm_pos hlt)) _
      · rw [kdTreeLeafSizes_of_le hm_pos (not_lt.mp hlt)]
        simp

/-- Total point count conservation across all KD-tree leaves. -/
theorem sum_kdTreeLeafSizes (totalPoints m : ℕ) :
    (kdTreeLeafSizes totalPoints m).sum = totalPoints := by
  induction totalPoints using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hm : m = 0
    · rw [kdTreeLeafSizes]; simp [hm]
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
      by_cases hlt : m < n
      · rw [kdTreeLeafSizes_of_gt hm_pos hlt, List.sum_append,
          ih _ (kdLeftSize_lt hm_pos hlt), ih _ (kdRightSize_lt hm_pos hlt),
          kdLeftSize_add_kdRightSize]
      · rw [kdTreeLeafSizes_of_le hm_pos (not_lt.mp hlt)]
        simp

private theorem kdTreeLeafSizes_two_pow_mul {m : ℕ} (hm : 0 < m) (r : ℕ) :
    ∀ s ∈ kdTreeLeafSizes (2 ^ r * m) m, s = m := by
  induction r with
  | zero =>
    rw [pow_zero, one_mul, kdTreeLeafSizes_of_le hm le_rfl]
    simp
  | succ r ih =>
    have hp : 1 < (2 : ℕ) ^ (r + 1) := Nat.one_lt_two_pow (Nat.succ_ne_zero r)
    have hgt : m < 2 ^ (r + 1) * m := by nlinarith
    have hnum : numTiles (2 ^ (r + 1) * m) m = 2 ^ (r + 1) := by
      rw [numTiles]
      have hup : 2 ^ (r + 1) * m + m - 1 < (2 ^ (r + 1) + 1) * m := by
        have hmul : (2 ^ (r + 1) + 1) * m = 2 ^ (r + 1) * m + m := by ring
        omega
      exact Nat.div_eq_of_lt_le (by omega) hup
    have hlog : Nat.log2 (2 ^ (r + 1) - 1) = r := by
      apply le_antisymm
      · apply Nat.lt_succ_iff.mp
        exact (Nat.log2_lt (by omega)).mpr (by omega)
      · exact (Nat.le_log2 (by omega)).mpr (by omega)
    have hleft : kdLeftSize (2 ^ (r + 1) * m) m = 2 ^ r * m := by
      simp only [kdLeftSize, hgt, ↓reduceIte, hnum, hlog]
    have hright : kdRightSize (2 ^ (r + 1) * m) m = 2 ^ r * m := by
      have hsum := kdLeftSize_add_kdRightSize (2 ^ (r + 1) * m) m
      rw [hleft] at hsum
      have hpow : 2 ^ (r + 1) * m = 2 ^ r * m + 2 ^ r * m := by
        rw [pow_succ]; ring
      omega
    rw [kdTreeLeafSizes_of_gt hm hgt, hleft, hright]
    intro s hs
    rcases List.mem_append.mp hs with hsL | hsR
    · exact ih s hsL
    · exact ih s hsR

/-- **Uniform KD-Tree Leaf Sizing (`vcfd.tex` lines 629–630)**: for any `totalPoints ≥ 1` and
tile size `m ≥ 1`, every leaf of the KD-tree cluster decomposition has exact size $m$ with the
possible exception of the rightmost leaf, whose size lies in $\{1, \dots, m\}$. -/
theorem kdTreeLeafSizes_uniform_except_last {totalPoints m : ℕ}
    (htot : 0 < totalPoints) (hm : 0 < m) :
    (∀ s ∈ (kdTreeLeafSizes totalPoints m).dropLast, s = m) ∧
      0 < (kdTreeLeafSizes totalPoints m).getLast (kdTreeLeafSizes_ne_nil totalPoints m) ∧
      (kdTreeLeafSizes totalPoints m).getLast (kdTreeLeafSizes_ne_nil totalPoints m) ≤ m := by
  induction totalPoints using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hlt : m < n
    · have hleft_eq :
          kdLeftSize n m = 2 ^ Nat.log2 (numTiles n m - 1) * m := by
        simp [kdLeftSize, hlt]
      have hR_pos : 0 < kdRightSize n m := kdRightSize_pos hm hlt
      have hR_lt : kdRightSize n m < n := kdRightSize_lt hm hlt
      obtain ⟨hR_drop, hR_last_pos, hR_last_le⟩ := ih (kdRightSize n m) hR_lt hR_pos
      have hR_ne : kdTreeLeafSizes (kdRightSize n m) m ≠ [] :=
        kdTreeLeafSizes_ne_nil _ _
      refine ⟨?_, ?_, ?_⟩
      · intro s hs
        rw [kdTreeLeafSizes_of_gt hm hlt, List.dropLast_append_of_ne_nil hR_ne,
          List.mem_append] at hs
        rcases hs with hsL | hsR
        · rw [hleft_eq] at hsL
          exact kdTreeLeafSizes_two_pow_mul hm _ s hsL
        · exact hR_drop s hsR
      · simp only [kdTreeLeafSizes_of_gt hm hlt, List.getLast_append_of_ne_nil _ hR_ne]
        exact hR_last_pos
      · simp only [kdTreeLeafSizes_of_gt hm hlt, List.getLast_append_of_ne_nil _ hR_ne]
        exact hR_last_le
    · have hle : n ≤ m := not_lt.mp hlt
      simp [kdTreeLeafSizes_of_le hm hle, htot, hle]

end TLRRepresentation

/-! ### 3. SPD Discretized Operator and Left-Looking Block Cholesky -/

section SPDAndLeftLookingCholesky

/-- **Symmetric Strictly Diagonally Dominant Matrices are Positive Definite**: any real symmetric
matrix $A$ satisfying $\sum_{j \neq i} |A_{ij}| < A_{ii}$ for all $i$ is `Matrix.PosDef`. -/
theorem posDef_of_isSymm_strictDiagDom {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hSymm : A.IsSymm)
    (hDom : ∀ i : ι, ∑ j ∈ Finset.univ.erase i, |A i j| < A i i) :
    A.PosDef := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hSymm.eq
  · have hpair : ∀ i j : ι,
        -(1 / 2 * (|A i j| * (x i ^ 2 + x j ^ 2))) ≤ x i * (A i j * x j) := by
      intro i j
      have habs : |x i * (A i j * x j)| ≤ 1 / 2 * (|A i j| * (x i ^ 2 + x j ^ 2)) := by
        rw [abs_mul, abs_mul]
        have hsq : 2 * (|x i| * |x j|) ≤ x i ^ 2 + x j ^ 2 := by
          nlinarith [sq_abs (x i), sq_abs (x j), sq_nonneg (|x i| - |x j|)]
        nlinarith [abs_nonneg (A i j)]
      linarith [neg_abs_le (x i * (A i j * x j))]
    have hoff_sum :
        -(∑ i : ι, (∑ j ∈ Finset.univ.erase i, |A i j|) * x i ^ 2) ≤
          ∑ i : ι, ∑ j ∈ Finset.univ.erase i, x i * (A i j * x j) := by
      have h1 :
          -(1 / 2 * ∑ i : ι, ∑ j ∈ Finset.univ.erase i, |A i j| * (x i ^ 2 + x j ^ 2)) ≤
            ∑ i : ι, ∑ j ∈ Finset.univ.erase i, x i * (A i j * x j) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_le_sum fun j _ ↦ hpair i j
      have hsplit :
          (∑ i : ι, ∑ j ∈ Finset.univ.erase i, |A i j| * (x i ^ 2 + x j ^ 2)) =
            2 * ∑ i : ι, (∑ j ∈ Finset.univ.erase i, |A i j|) * x i ^ 2 := by
        have hadd :
            (∑ i : ι, ∑ j ∈ Finset.univ.erase i, |A i j| * (x i ^ 2 + x j ^ 2)) =
              (∑ i : ι, ∑ j ∈ Finset.univ.erase i, |A i j| * x i ^ 2) +
                (∑ i : ι, ∑ j ∈ Finset.univ.erase i, |A i j| * x j ^ 2) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ mul_add _ _ _
        have hswap :
            (∑ i : ι, ∑ j ∈ Finset.univ.erase i, |A i j| * x j ^ 2) =
              ∑ i : ι, ∑ j ∈ Finset.univ.erase i, |A i j| * x i ^ 2 := by
          have herase : ∀ (f : ι → ι → ℝ) (i : ι),
              ∑ j ∈ Finset.univ.erase i, f i j = ∑ j : ι, if j = i then 0 else f i j := by
            intro f i
            have h0 := Finset.add_sum_erase Finset.univ
              (fun j ↦ if j = i then (0 : ℝ) else f i j) (Finset.mem_univ i)
            simp only [↓reduceIte, zero_add] at h0
            rw [← h0]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            simp [(Finset.mem_erase.mp hj).1]
          rw [Finset.sum_congr rfl fun i _ ↦ herase (fun a b ↦ |A a b| * x b ^ 2) i,
            Finset.sum_congr rfl fun i _ ↦ herase (fun a b ↦ |A a b| * x a ^ 2) i,
            Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hij : i = j
          · subst hij; simp
          · have hji : j ≠ i := Ne.symm hij
            simp [hij, hji, hSymm.apply j i]
        rw [hadd, hswap, two_mul]
        refine congrArg₂ (· + ·) ?_ ?_ <;>
          exact Finset.sum_congr rfl fun i _ ↦ (Finset.sum_mul _ _ _).symm
      linarith
    have hdiag_strict :
        ∑ i : ι, (∑ j ∈ Finset.univ.erase i, |A i j|) * x i ^ 2 <
          ∑ i : ι, A i i * x i ^ 2 := by
      have hfn_ne : (⇑x : ι → ℝ) ≠ 0 := DFunLike.coe_injective.ne hx
      obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hfn_ne
      refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
      · exact mul_le_mul_of_nonneg_right (hDom i).le (sq_nonneg _)
      · exact mul_lt_mul_of_pos_right (hDom i₀) (sq_pos_of_ne_zero hi₀)
    have hquad :
        (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * A i j * xj) =
          (∑ i : ι, A i i * x i ^ 2) +
            ∑ i : ι, ∑ j ∈ Finset.univ.erase i, x i * (A i j * x j) := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [star_trivial]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _
    linarith

/-- Adding a symmetric positive semi-definite matrix `C` preserves positive definiteness of `A`. -/
theorem posDef_add_posSemidef {ι : Type*}
    {A C : Matrix ι ι ℝ} (hA : A.PosDef) (hC : C.PosSemidef) :
    (A + C).PosDef := by
  refine ⟨Matrix.IsHermitian.add hA.1 hC.1, fun x hx ↦ ?_⟩
  have h1 := hA.2 hx
  have h2 := hC.2 x
  have hsum :
      (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (A + C) i j * xj) =
        (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * A i j * xj) +
          (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * C i j * xj) := by
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun i _ ↦ ?_
    rw [← Finsupp.sum_add]
    refine Finsupp.sum_congr fun j _ ↦ ?_
    simp only [Matrix.add_apply]
    ring
  linarith

/-- Off-diagonal interior nonlocal stiffness matrix $B$ (`vcfd.tex` eq. (32)):
$B_{ij} = -2 w_{\mathrm{vol}}\,\gamma(x_i, x_j)$ for $i \neq j$ and $B_{ii} = 0$. -/
noncomputable def discreteOffDiagB {n : ℕ} {ι : Type*} [DecidableEq ι] (wVol : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin n))
    (κ β : EuclideanSpace ℝ (Fin n) → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else -2 * wVol * varOrderKernel κ β (x i) (x j)

/-- Definitional unfolding of `discreteOffDiagB`. -/
theorem discreteOffDiagB_def {n : ℕ} {ι : Type*} [DecidableEq ι] (wVol : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin n))
    (κ β : EuclideanSpace ℝ (Fin n) → ℝ) :
    discreteOffDiagB wVol x κ β =
      Matrix.of fun i j ↦ if i = j then 0 else -2 * wVol * varOrderKernel κ β (x i) (x j) :=
  rfl

/-- Entrywise evaluation of `discreteOffDiagB`. -/
@[simp, grind =]
theorem discreteOffDiagB_apply {n : ℕ} {ι : Type*} [DecidableEq ι] (wVol : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin n))
    (κ β : EuclideanSpace ℝ (Fin n) → ℝ) (i j : ι) :
    discreteOffDiagB wVol x κ β i j =
      if i = j then 0 else -2 * wVol * varOrderKernel κ β (x i) (x j) :=
  rfl

/-- Symmetry of `discreteOffDiagB`. -/
theorem isSymm_discreteOffDiagB {n : ℕ} {ι : Type*} [DecidableEq ι] (wVol : ℝ)
    (x : ι → EuclideanSpace ℝ (Fin n))
    (κ β : EuclideanSpace ℝ (Fin n) → ℝ) :
    (discreteOffDiagB wVol x κ β).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, discreteOffDiagB_apply, varOrderKernel_symm]
  by_cases hij : j = i
  · subst hij; simp
  · have hji : i ≠ j := Ne.symm hij
    simp [hij, hji]

/-- Diagonal boundary-lumping matrix $D$ (`vcfd.tex` eq. (33)):
$D_i = 2 w_{\mathrm{vol}} \sum_{j \neq i} \gamma(x_i, x_j) + d_{\Omega_0, i}$, where
$d_{\Omega_0, i} = 2 w_{\mathrm{vol}} \sum_{y \in \Omega_0} \gamma(x_i, y) > 0$ encodes the
homogeneous Dirichlet volume constraint on $\Omega_0$. -/
noncomputable def discreteDirichletD {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (wVol : ℝ) (x : ι → EuclideanSpace ℝ (Fin n))
    (κ β : EuclideanSpace ℝ (Fin n) → ℝ)
    (dirichletDiag : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal fun i ↦
    2 * wVol * (∑ j ∈ Finset.univ.erase i, varOrderKernel κ β (x i) (x j)) + dirichletDiag i

/-- Definitional unfolding of `discreteDirichletD`. -/
theorem discreteDirichletD_def {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (wVol : ℝ) (x : ι → EuclideanSpace ℝ (Fin n))
    (κ β : EuclideanSpace ℝ (Fin n) → ℝ)
    (dirichletDiag : ι → ℝ) :
    discreteDirichletD wVol x κ β dirichletDiag =
      Matrix.diagonal fun i ↦
        2 * wVol * (∑ j ∈ Finset.univ.erase i, varOrderKernel κ β (x i) (x j)) +
          dirichletDiag i :=
  rfl

/-- Full discretized symmetric nonlocal diffusion operator $A = B + D + C$ (`vcfd.tex` lines
364 & 506), combining the interior interaction matrix $B$, the Dirichlet volume-constraint
diagonal $D$, and the symmetric singularity-correction stencil $C$. -/
noncomputable def discreteNonlocalOp {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (wVol : ℝ) (x : ι → EuclideanSpace ℝ (Fin n))
    (κ β : EuclideanSpace ℝ (Fin n) → ℝ)
    (dirichletDiag : ι → ℝ) (C : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  discreteOffDiagB wVol x κ β + discreteDirichletD wVol x κ β dirichletDiag + C

/-- Definitional unfolding of `discreteNonlocalOp`. -/
theorem discreteNonlocalOp_def {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (wVol : ℝ) (x : ι → EuclideanSpace ℝ (Fin n))
    (κ β : EuclideanSpace ℝ (Fin n) → ℝ)
    (dirichletDiag : ι → ℝ) (C : Matrix ι ι ℝ) :
    discreteNonlocalOp wVol x κ β dirichletDiag C =
      discreteOffDiagB wVol x κ β + discreteDirichletD wVol x κ β dirichletDiag + C :=
  rfl

/-- Strict diagonal dominance and positive definiteness of $B + D$ when $w_{\mathrm{vol}} > 0$,
grid nodes $x_i$ are distinct, $\kappa > 0$, and exterior Dirichlet lumping
$d_{\Omega_0, i} > 0$. -/
theorem posDef_discreteOffDiagB_add_dirichletD {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {wVol : ℝ} (hw : 0 < wVol)
    {x : ι → EuclideanSpace ℝ (Fin n)} (hx : Function.Injective x)
    {κ β : EuclideanSpace ℝ (Fin n) → ℝ} (hκ : ∀ z, 0 < κ z)
    {dirichletDiag : ι → ℝ} (hdir : ∀ i, 0 < dirichletDiag i) :
    (discreteOffDiagB wVol x κ β + discreteDirichletD wVol x κ β dirichletDiag).PosDef := by
  refine posDef_of_isSymm_strictDiagDom ?_ fun i ↦ ?_
  · exact (isSymm_discreteOffDiagB wVol x κ β).add (Matrix.isSymm_diagonal _)
  · have hdiag :
        (discreteOffDiagB wVol x κ β + discreteDirichletD wVol x κ β dirichletDiag) i i =
          2 * wVol * (∑ j ∈ Finset.univ.erase i, varOrderKernel κ β (x i) (x j)) +
            dirichletDiag i := by
      simp [discreteOffDiagB_apply, discreteDirichletD_def]
    have hoff :
        ∑ j ∈ Finset.univ.erase i,
            |(discreteOffDiagB wVol x κ β + discreteDirichletD wVol x κ β dirichletDiag) i j| =
          2 * wVol * (∑ j ∈ Finset.univ.erase i, varOrderKernel κ β (x i) (x j)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hxy : x j ≠ x i := fun h ↦ hij (hx h).symm
      have hk_pos : 0 < varOrderKernel κ β (x i) (x j) :=
        varOrderKernel_pos hxy (hκ (x i)) (hκ (x j))
      simp only [Matrix.add_apply, discreteOffDiagB_apply, discreteDirichletD_def,
        Matrix.diagonal_apply_ne _ hij, hij, ↓reduceIte, add_zero]
      rw [abs_of_neg (by nlinarith)]
      ring
    linarith [hdir i]

/-- **SPD Theorem for the Discretized Nonlocal Diffusion Operator**: for $w_{\mathrm{vol}} > 0$,
distinct grid nodes $x_i$, positive diffusivity $\kappa > 0$, positive exterior Dirichlet volume
lumping $d_{\Omega_0, i} > 0$, and any symmetric positive semi-definite singularity correction
$C$, the full discrete operator $A = B + D + C$ is symmetric positive definite (`Matrix.PosDef`). -/
theorem posDef_discreteNonlocalOp {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {wVol : ℝ} (hw : 0 < wVol)
    {x : ι → EuclideanSpace ℝ (Fin n)} (hx : Function.Injective x)
    {κ β : EuclideanSpace ℝ (Fin n) → ℝ} (hκ : ∀ z, 0 < κ z)
    {dirichletDiag : ι → ℝ} (hdir : ∀ i, 0 < dirichletDiag i)
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) :
    (discreteNonlocalOp wVol x κ β dirichletDiag C).PosDef := by
  rw [discreteNonlocalOp_def]
  exact posDef_add_posSemidef (posDef_discreteOffDiagB_add_dirichletD hw hx hκ hdir) hC

/-- Every diagonal $m \times m$ tile $A_{kk}$ of an SPD block matrix $A$ is positive definite. -/
theorem posDef_tile_diag {nb m : ℕ}
    {A : Matrix (Fin nb × Fin m) (Fin nb × Fin m) ℝ} (hA : A.PosDef) (k : Fin nb) :
    (A.tile k k).PosDef := by
  have hinj : Function.Injective (fun r : Fin m ↦ (k, r)) := fun _ _ h ↦ (Prod.mk.inj h).2
  have heq : A.tile k k = A.submatrix (fun r : Fin m ↦ (k, r)) (fun r : Fin m ↦ (k, r)) := rfl
  rw [heq]
  exact hA.submatrix hinj

/-- **Left-Looking TLR Schur Update Factorization (`vcfd.tex` eq. (45))**:
$$A(i, k) - \sum_{j < k}
    \bigl(U(i, j) V(i, j)^{\mathsf{T}}\bigr)\bigl(U(k, j) V(k, j)^{\mathsf{T}}\bigr)^{\mathsf{T}}
  = A(i, k) - \sum_{j < k}
    U(i, j)\bigl(V(i, j)^{\mathsf{T}} V(k, j)\bigr) U(k, j)^{\mathsf{T}}.$$ -/
theorem tlrLeftLookingUpdate_eq {nb m r : ℕ} (i k : Fin nb)
    (A_ik : Matrix (Fin m) (Fin m) ℝ)
    (U V : Fin nb → Fin nb → Matrix (Fin m) (Fin r) ℝ) :
    A_ik - ∑ j ∈ Finset.Iio k,
        (U i j * (V i j)ᵀ) * (U k j * (V k j)ᵀ)ᵀ =
      A_ik - ∑ j ∈ Finset.Iio k,
        U i j * ((V i j)ᵀ * V k j) * (U k j)ᵀ :=
  Matrix.lowRankUpdate_eq (Finset.Iio k) A_ik (U i) (V i) (U k) (V k)

/-- Arithmetic operation count bound $n_b m^3 + n_b^2 (k m^2) + n_b^3 (k m)$ for left-looking
TLR Cholesky factorization (`Algorithm 1` with rank-$k$ tiles of size $m \times m$). -/
def tlrCholeskyOps (nb m k : ℕ) : ℕ :=
  nb * m ^ 3 + nb ^ 2 * (k * m ^ 2) + nb ^ 3 * (k * m)

/-- Definitional unfolding of `tlrCholeskyOps`. -/
theorem tlrCholeskyOps_def (nb m k : ℕ) :
    tlrCholeskyOps nb m k = nb * m ^ 3 + nb ^ 2 * (k * m ^ 2) + nb ^ 3 * (k * m) :=
  rfl

/-- **$O(k N^2)$ TLR Cholesky Complexity**: when $n_b = m$ and $N = m^2$ ($m = \sqrt{N}$), the
left-looking TLR Cholesky operation count equals $(2k + 1) N^2$, improving on $O(N^3)$ dense
Cholesky factorization. -/
theorem tlrCholeskyOps_square_eq (m k : ℕ) :
    tlrCholeskyOps m m k = (2 * k + 1) * (m ^ 2) ^ 2 := by
  rw [tlrCholeskyOps_def]
  ring

end SPDAndLeftLookingCholesky

/-! ### 4. Empirical Convergence Rate and End-to-End 2D Benchmark Pipeline -/

section NumericalResultsSection6

/-- Two-grid empirical convergence order $p = \log(\|e^h\| / \|e^{h/2}\|) / \log 2$ defined by
$\|e^h\| / \|e^{h/2}\| = 2^p$ (`vcfd.tex` line 701). -/
noncomputable def convergenceOrder (e_h e_h2 : ℝ) : ℝ :=
  Real.log (e_h / e_h2) / Real.log 2

/-- Definitional unfolding of `convergenceOrder`. -/
theorem convergenceOrder_def (e_h e_h2 : ℝ) :
    convergenceOrder e_h e_h2 = Real.log (e_h / e_h2) / Real.log 2 :=
  rfl

/-- Exact recovery of the error ratio $2^p = \|e^h\| / \|e^{h/2}\|$ from `convergenceOrder`. -/
theorem two_rpow_convergenceOrder {e_h e_h2 : ℝ} (he1 : 0 < e_h) (he2 : 0 < e_h2) :
    (2 : ℝ) ^ convergenceOrder e_h e_h2 = e_h / e_h2 := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [convergenceOrder_def, Real.rpow_def_of_pos two_pos,
    mul_div_cancel₀ _ hlog2, Real.exp_log (div_pos he1 he2)]

/-- Exact convergence order $p$ for algebraic grid refinement error $e(h) = C h^p$ ($C, h > 0$). -/
theorem convergenceOrder_power_law {C h p : ℝ} (hC : 0 < C) (hh : 0 < h) :
    convergenceOrder (C * h ^ p) (C * (h / 2) ^ p) = p := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hh2 : 0 < h / 2 := half_pos hh
  have hratio : (C * h ^ p) / (C * (h / 2) ^ p) = (2 : ℝ) ^ p := by
    rw [mul_div_mul_left _ _ hC.ne', ← Real.div_rpow hh.le hh2.le]
    congr 1
    field_simp [hh.ne']
  rw [convergenceOrder_def, hratio, Real.log_rpow two_pos, mul_div_cancel_right₀ _ hlog2]

/-- First-order convergence ($p = 1$) for $O(h)$ error decay $e(h) = C h$ (`vcfd.tex` Sections
6.1–6.2, Figs. 5 and 7). -/
theorem convergenceOrder_first_order {C h : ℝ} (hC : 0 < C) (hh : 0 < h) :
    convergenceOrder (C * h) (C * (h / 2)) = 1 := by
  simpa only [Real.rpow_one] using convergenceOrder_power_law (p := 1) hC hh

/-- **End-to-End 2D Benchmark Pipeline Theorem (`vcfd.tex` Section 6.2)**:
for the 2D variable-diffusivity and variable-order benchmark profiles `kappa2DExample` and
`beta2DExample` on a Cartesian grid of $N = m^2$ points partitioned into $n_b = m$ tiles of
size $m$:
1. `kappa2DExample` is smooth and strictly positive ($\kappa(x) \ge 1$) and `beta2DExample` is
   smooth with $\beta(x) \in (0, 1)$ everywhere;
2. the TLR format achieves $O(k N^{1.5})$ storage (`tlrStorageWords m m k ≤ (2k + 1) N m`) and
   $O(k N^2)$ left-looking Cholesky complexity (`tlrCholeskyOps m m k = (2k + 1) N^2`);
3. on every $\eta$-admissible pair of cluster bounding boxes $(B_t, B_s)$ ($\eta > 0$), the
   discretized kernel block with reference order $\beta_0 \in (0, 1)$ admits an explicit rank-$d^2$
   Chebyshev approximation with exponential decay $O((4\eta / (4\eta + 1))^d)$;
4. for any injective grid ordering $x : \mathrm{Fin}\,m \times \mathrm{Fin}\,m \to \mathbb{R}^2$,
   volume weight $w_{\mathrm{vol}} > 0$, positive exterior Dirichlet lumping $d_{\Omega_0} > 0$,
   and symmetric positive semi-definite correction $C$, the assembled operator
   $A = B + D + C$ is SPD (`A.PosDef`), all diagonal tiles $A_{kk}$ are SPD, and
   `hA.leftLookingCholesky * hA.leftLookingCholeskyᵀ = A` gives the exact block-tiled
   left-looking Cholesky factorization. -/
theorem section6_2D_benchmark_pipeline (m k : ℕ)
    {wVol η β₀ : ℝ} (hw : 0 < wVol) (hη : 0 < η) (hβ₀ : β₀ ∈ Set.Ioo (0 : ℝ) 1)
    {x : Fin m × Fin m → EuclideanSpace ℝ (Fin 2)} (hx : Function.Injective x)
    {dirichletDiag : Fin m × Fin m → ℝ} (hdir : ∀ p, 0 < dirichletDiag p)
    {C : Matrix (Fin m × Fin m) (Fin m × Fin m) ℝ} (hC : C.PosSemidef) :
    (∀ z, 1 ≤ kappa2DExample z) ∧
      (∀ z, beta2DExample z ∈ Set.Ioo (0 : ℝ) 1) ∧
      tlrStorageWords m m k ≤ (2 * k + 1) * (m ^ 2) * m ∧
      tlrCholeskyOps m m k = (2 * k + 1) * (m ^ 2) ^ 2 ∧
      (∃ C_err : ℝ, 0 < C_err ∧
        ∀ (Bt Bs : NumericalAnalysis.AxisBox 2),
          NumericalAnalysis.IsAdmissibleBoxes Bt Bs η →
          ∀ (d : ℕ) (hd : 1 ≤ d)
            (xt : Fin m → EuclideanSpace ℝ (Fin 2)) (_ : ∀ i, xt i ∈ Bt.toSet)
            (xs : Fin m → EuclideanSpace ℝ (Fin 2)) (_ : ∀ j, xs j ∈ Bs.toSet),
            let α : Fin m → ℝ := fun i ↦ wVol * Real.sqrt (kappa2DExample (xt i))
            let βw : Fin m → ℝ := fun j ↦ Real.sqrt (kappa2DExample (xs j))
            let U := NumericalAnalysis.rpowKernelLeftFactor Bt d hd xt α
            let V := NumericalAnalysis.rpowKernelRightFactor Bt d hd
              (symmSingularityOrder 2 β₀) xs βw
            ‖(Matrix.of fun i j ↦
                wVol * varOrderKernel kappa2DExample (fun _ ↦ β₀) (xt i) (xs j)) - U * Vᵀ‖ ≤
              Real.sqrt (∑ i : Fin m, (α i) ^ 2) * Real.sqrt (∑ j : Fin m, (βw j) ^ 2) *
                (C_err /
                  NumericalAnalysis.boxDist Bt.toSet Bs.toSet ^ symmSingularityOrder 2 β₀) *
                chebyshevDecayRate η ^ d) ∧
      ∃ hA : (discreteNonlocalOp wVol x kappa2DExample beta2DExample dirichletDiag C).PosDef,
        (∀ p : Fin m,
          ((discreteNonlocalOp wVol x kappa2DExample beta2DExample dirichletDiag C).tile
            p p).PosDef) ∧
        hA.leftLookingCholesky * hA.leftLookingCholeskyᵀ =
          discreteNonlocalOp wVol x kappa2DExample beta2DExample dirichletDiag C := by
  have hκ_pos : ∀ z, 0 < kappa2DExample z := fun z ↦ by linarith [one_le_kappa2DExample z]
  have hκ_nonneg : ∀ z, 0 ≤ kappa2DExample z := fun z ↦ (hκ_pos z).le
  have hA : (discreteNonlocalOp wVol x kappa2DExample beta2DExample dirichletDiag C).PosDef :=
    posDef_discreteNonlocalOp hw hx hκ_pos hdir hC
  refine ⟨one_le_kappa2DExample, beta2DExample_mem_Ioo,
    tlrStorageWords_square_le m k, tlrCholeskyOps_square_eq m k,
    frobenius_norm_symmConstOrderBlock_sub_le (by omega) hβ₀.1 hη hκ_nonneg,
    hA, fun p ↦ posDef_tile_diag hA p, hA.leftLookingCholesky_mul_transpose⟩

end NumericalResultsSection6

end Papers.arxiv_2108_12772
