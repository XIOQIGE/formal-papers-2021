module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyong Zhou, "Block sparse signal recovery
   via minimizing the block $q$-ratio sparsity", arXiv:2103.07145 (v1),
   https://arxiv.org/abs/2103.07145. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.BlockLp.Basic
public import PaperLib.Analysis.Normed.BlockLp.QRatioSparsity

/-!
# Core Definitions and Problem Formulations for Block $q$-Ratio Sparsity Recovery

This module defines the optimization problems, null space property, sparsity thresholds, and
shared block-splitting cone inequalities for block sparse signal recovery via minimizing the
block $q$-ratio sparsity `k_q(z) = (‖z‖_{2,1} / ‖z‖_{2,q}) ^ (q / (q - 1))` with `1 < q ≤ ∞`.

## Main declarations

- `Papers.arxiv_2103_07145.blockRatioExponent`,
  `Papers.arxiv_2103_07145.negBlockRatioExponent`
- `Papers.arxiv_2103_07145.IsL2ConstrainedMin`,
  `Papers.arxiv_2103_07145.IsL2TopConstrainedMin`,
  `Papers.arxiv_2103_07145.IsNoiselessMin`,
  `Papers.arxiv_2103_07145.IsUniqueNoiselessMin`,
  `Papers.arxiv_2103_07145.BlockNullSpaceProp`,
  `Papers.arxiv_2103_07145.unconstrainedObj`,
  `Papers.arxiv_2103_07145.IsUnconstrainedMin`
- `Papers.arxiv_2103_07145.compressibleThreshold`,
  `Papers.arxiv_2103_07145.unconstrainedCompressibleThreshold`
- `Papers.arxiv_2103_07145.isUniqueNoiselessMin_self_iff_blockNullSpaceProp`,
  `Papers.arxiv_2103_07145.blockLpNorm_sub_le_cone_of_ratio_le`

## Source correspondence

- `arXiv:2103.07145`
  `Block_sparse_signal_recovery_via_minimizing_block_q-ratio_sparsity.tex`:
  - Constrained $\ell_2$ model (``): `IsL2ConstrainedMin`.
  - Constrained $\ell_{2,\infty}$ model (``): `IsL2TopConstrainedMin`.
  - Noiseless model (``) and null space property (``):
    `IsNoiselessMin`, `IsUniqueNoiselessMin`, `BlockNullSpaceProp`,
    `isUniqueNoiselessMin_self_iff_blockNullSpaceProp`.
  - Unconstrained model (``): `unconstrainedObj`, `IsUnconstrainedMin`.
  - Compressible thresholds `B_q(k, x)` and `B_{κ, q}(k, x)`: `compressibleThreshold`,
    `unconstrainedCompressibleThreshold`.

## Formalization Notes

None.
-/

@[expose] public section

open EuclideanSpace Filter Finset Real
open scoped ENNReal Matrix.Norms.L2Operator

namespace Papers.arxiv_2103_07145

/-! ### Exponent Helpers -/

section Exponents

/-- Dual-ratio exponent `1 - 1 / q` for `q : ℝ≥0∞`, taking its limit value `1` at `q = ∞`. -/
noncomputable def blockRatioExponent (q : ℝ≥0∞) : ℝ :=
  if q = ⊤ then 1 else 1 - 1 / q.toReal

/-- Definitional equation for `blockRatioExponent`. -/
theorem blockRatioExponent_def (q : ℝ≥0∞) :
    blockRatioExponent q = if q = ⊤ then 1 else 1 - 1 / q.toReal := rfl

@[simp, grind =]
theorem blockRatioExponent_top : blockRatioExponent ⊤ = 1 := rfl

/-- Evaluation of `blockRatioExponent q` as `1 - 1 / q.toReal` for all `q : ℝ≥0∞`. -/
theorem blockRatioExponent_eq (q : ℝ≥0∞) :
    blockRatioExponent q = 1 - 1 / q.toReal := by
  rcases eq_or_ne q ⊤ with rfl | htop
  · simp
  · exact ite_eq_right_iff.mpr fun h ↦ (htop h).elim

/-- Positivity of `blockRatioExponent q` for all `1 < q ≤ ∞`. -/
theorem blockRatioExponent_pos {q : ℝ≥0∞} (hq : 1 < q) :
    0 < blockRatioExponent q := by
  rw [blockRatioExponent_eq]
  exact Real.one_sub_inv_pos hq

/-- Product identity `blockRatioExponent q * Real.qRatioExponent q = 1` for `1 < q ≤ ∞`. -/
theorem blockRatioExponent_mul_qRatioExponent {q : ℝ≥0∞} (hq : 1 < q) :
    blockRatioExponent q * Real.qRatioExponent q = 1 := by
  rw [blockRatioExponent_eq]
  exact Real.one_sub_inv_mul_qRatioExponent hq

/-- Product identity `Real.qRatioExponent q * blockRatioExponent q = 1` for `1 < q ≤ ∞`. -/
theorem qRatioExponent_mul_blockRatioExponent {q : ℝ≥0∞} (hq : 1 < q) :
    Real.qRatioExponent q * blockRatioExponent q = 1 := by
  rw [blockRatioExponent_eq]
  exact Real.qRatioExponent_mul_one_sub_inv hq

/-- Negative dual-ratio exponent `1 / q - 1` for `q : ℝ≥0∞`, taking value `-1` at `q = ∞`. -/
noncomputable def negBlockRatioExponent (q : ℝ≥0∞) : ℝ :=
  if q = ⊤ then -1 else 1 / q.toReal - 1

/-- Definitional equation for `negBlockRatioExponent`. -/
theorem negBlockRatioExponent_def (q : ℝ≥0∞) :
    negBlockRatioExponent q = if q = ⊤ then -1 else 1 / q.toReal - 1 := rfl

@[simp, grind =]
theorem negBlockRatioExponent_top : negBlockRatioExponent ⊤ = -1 := rfl

/-- Relation `negBlockRatioExponent q = -blockRatioExponent q` for all `q : ℝ≥0∞`. -/
theorem negBlockRatioExponent_eq_neg (q : ℝ≥0∞) :
    negBlockRatioExponent q = -blockRatioExponent q := by
  rcases eq_or_ne q ⊤ with rfl | htop
  · simp
  · rw [negBlockRatioExponent_def, blockRatioExponent_def, ite_eq_right htop, ite_eq_right htop]
    ring

/-- Evaluation `negBlockRatioExponent q = 1 / q.toReal - 1` for all `q : ℝ≥0∞`. -/
theorem negBlockRatioExponent_eq (q : ℝ≥0∞) :
    negBlockRatioExponent q = 1 / q.toReal - 1 := by
  rw [negBlockRatioExponent_eq_neg, blockRatioExponent_eq]
  ring

/-- Inverse relation `x ^ negBlockRatioExponent q = (x ^ blockRatioExponent q)⁻¹` for `0 ≤ x`. -/
theorem rpow_negBlockRatioExponent {x : ℝ} (hx : 0 ≤ x) (q : ℝ≥0∞) :
    x ^ negBlockRatioExponent q = (x ^ blockRatioExponent q)⁻¹ := by
  rw [negBlockRatioExponent_eq_neg, Real.rpow_neg hx]

end Exponents

/-! ### Optimization Problems and Null Space Property -/

section OptimizationProblems

section Noiseless

variable {m α : Type*} {ι : α → Type*}
  [Fintype α] [∀ j, Fintype (ι j)] [DecidableEq α] [∀ j, DecidableEq (ι j)]

/-- Global minimizer predicate for the noiseless $\ell_{2,1}/\ell_{2,q}$ problem:
`xHat ≠ 0`, `A xHat = A x`, and `‖xHat‖_{2,1} / ‖xHat‖_{2,q} ≤ ‖z‖_{2,1} / ‖z‖_{2,q}` for all
nonzero `z` with `A z = A x`. -/
def IsNoiselessMin (A : Matrix m (Σ j : α, ι j) ℝ) (q : ℝ≥0∞)
    (x xHat : EuclideanSpace ℝ (Σ j : α, ι j)) : Prop :=
  xHat ≠ 0 ∧
    Matrix.toEuclideanLin A xHat = Matrix.toEuclideanLin A x ∧
    ∀ z : EuclideanSpace ℝ (Σ j : α, ι j),
      z ≠ 0 → Matrix.toEuclideanLin A z = Matrix.toEuclideanLin A x →
        blockLpNorm xHat 1 / blockLpNorm xHat q ≤ blockLpNorm z 1 / blockLpNorm z q

/-- Unfolding equivalence for `IsNoiselessMin`. -/
theorem isNoiselessMin_iff (A : Matrix m (Σ j : α, ι j) ℝ) (q : ℝ≥0∞)
    (x xHat : EuclideanSpace ℝ (Σ j : α, ι j)) :
    IsNoiselessMin A q x xHat ↔
      xHat ≠ 0 ∧
        Matrix.toEuclideanLin A xHat = Matrix.toEuclideanLin A x ∧
        ∀ z : EuclideanSpace ℝ (Σ j : α, ι j),
          z ≠ 0 → Matrix.toEuclideanLin A z = Matrix.toEuclideanLin A x →
            blockLpNorm xHat 1 / blockLpNorm xHat q ≤ blockLpNorm z 1 / blockLpNorm z q :=
  Iff.rfl

/-- Strict unique global minimizer predicate for the noiseless $\ell_{2,1}/\ell_{2,q}$ problem. -/
def IsUniqueNoiselessMin (A : Matrix m (Σ j : α, ι j) ℝ) (q : ℝ≥0∞)
    (x xHat : EuclideanSpace ℝ (Σ j : α, ι j)) : Prop :=
  xHat ≠ 0 ∧
    Matrix.toEuclideanLin A xHat = Matrix.toEuclideanLin A x ∧
    ∀ z : EuclideanSpace ℝ (Σ j : α, ι j),
      z ≠ 0 → Matrix.toEuclideanLin A z = Matrix.toEuclideanLin A x → z ≠ xHat →
        blockLpNorm xHat 1 / blockLpNorm xHat q < blockLpNorm z 1 / blockLpNorm z q

/-- Unfolding equivalence for `IsUniqueNoiselessMin`. -/
theorem isUniqueNoiselessMin_iff (A : Matrix m (Σ j : α, ι j) ℝ) (q : ℝ≥0∞)
    (x xHat : EuclideanSpace ℝ (Σ j : α, ι j)) :
    IsUniqueNoiselessMin A q x xHat ↔
      xHat ≠ 0 ∧
        Matrix.toEuclideanLin A xHat = Matrix.toEuclideanLin A x ∧
        ∀ z : EuclideanSpace ℝ (Σ j : α, ι j),
          z ≠ 0 → Matrix.toEuclideanLin A z = Matrix.toEuclideanLin A x → z ≠ xHat →
            blockLpNorm xHat 1 / blockLpNorm xHat q < blockLpNorm z 1 / blockLpNorm z q :=
  Iff.rfl

/-- A unique noiseless minimizer is a noiseless minimizer. -/
theorem IsUniqueNoiselessMin.isNoiselessMin {A : Matrix m (Σ j : α, ι j) ℝ} {q : ℝ≥0∞}
    {x xHat : EuclideanSpace ℝ (Σ j : α, ι j)} (h : IsUniqueNoiselessMin A q x xHat) :
    IsNoiselessMin A q x xHat := by
  refine ⟨h.1, h.2.1, fun z hz hAz ↦ ?_⟩
  rcases eq_or_ne z xHat with rfl | hne
  · exact le_rfl
  · exact (h.2.2 z hz hAz hne).le

/-- Any noiseless minimizer coincides with the unique noiseless minimizer. -/
theorem IsUniqueNoiselessMin.unique {A : Matrix m (Σ j : α, ι j) ℝ} {q : ℝ≥0∞}
    {x xHat z : EuclideanSpace ℝ (Σ j : α, ι j)}
    (hu : IsUniqueNoiselessMin A q x xHat) (hz : IsNoiselessMin A q x z) :
    z = xHat := by
  by_contra hne
  have hlt := hu.2.2 z hz.1 hz.2.1 hne
  have hle := hz.2.2 xHat hu.1 hu.2.1
  linarith

/-- Null space property for `A` at `x` with exponent `q`:
`‖x‖_{2,1} / ‖x‖_{2,q} < ‖x + h‖_{2,1} / ‖x + h‖_{2,q}` for every nonzero `h ∈ ker A` with
`x + h ≠ 0`. -/
def BlockNullSpaceProp (A : Matrix m (Σ j : α, ι j) ℝ) (q : ℝ≥0∞)
    (x : EuclideanSpace ℝ (Σ j : α, ι j)) : Prop :=
  ∀ h : EuclideanSpace ℝ (Σ j : α, ι j),
    h ∈ LinearMap.ker (Matrix.toEuclideanLin A) → h ≠ 0 → x + h ≠ 0 →
      blockLpNorm x 1 / blockLpNorm x q < blockLpNorm (x + h) 1 / blockLpNorm (x + h) q

/-- Unfolding equivalence for `BlockNullSpaceProp`. -/
theorem blockNullSpaceProp_iff (A : Matrix m (Σ j : α, ι j) ℝ) (q : ℝ≥0∞)
    (x : EuclideanSpace ℝ (Σ j : α, ι j)) :
    BlockNullSpaceProp A q x ↔
      ∀ h : EuclideanSpace ℝ (Σ j : α, ι j),
        h ∈ LinearMap.ker (Matrix.toEuclideanLin A) → h ≠ 0 → x + h ≠ 0 →
          blockLpNorm x 1 / blockLpNorm x q < blockLpNorm (x + h) 1 / blockLpNorm (x + h) q :=
  Iff.rfl

/-- Sufficient and necessary null space condition for exact noiseless recovery: for `x ≠ 0`,
`x` is the unique solution to the noiseless $\ell_{2,1}/\ell_{2,q}$ minimization problem if and
only if `BlockNullSpaceProp A q x` holds. -/
theorem isUniqueNoiselessMin_self_iff_blockNullSpaceProp (A : Matrix m (Σ j : α, ι j) ℝ)
    (q : ℝ≥0∞) {x : EuclideanSpace ℝ (Σ j : α, ι j)} (hx : x ≠ 0) :
    IsUniqueNoiselessMin A q x x ↔ BlockNullSpaceProp A q x := by
  rw [isUniqueNoiselessMin_iff, blockNullSpaceProp_iff]
  refine ⟨fun ⟨_, _, hMin⟩ h hker hh0 hxh0 ↦ ?_, fun hNSP ↦ ⟨hx, rfl, fun z hz0 hAz hzx ↦ ?_⟩⟩
  · rw [LinearMap.mem_ker] at hker
    have hAz : Matrix.toEuclideanLin A (x + h) = Matrix.toEuclideanLin A x := by
      rw [map_add, hker, add_zero]
    have hne : x + h ≠ x := fun heq ↦ hh0 (add_left_cancel (heq.trans (add_zero x).symm))
    exact hMin (x + h) hxh0 hAz hne
  · have hker : z - x ∈ LinearMap.ker (Matrix.toEuclideanLin A) := by
      rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
      exact hAz
    have hsub0 : z - x ≠ 0 := sub_ne_zero.mpr hzx
    have hadd : x + (z - x) = z := add_sub_cancel x z
    simpa [hadd] using hNSP (z - x) hker hsub0 (by rwa [hadd])

end Noiseless

section L2NormedMeas

variable {m α : Type*} {ι : α → Type*}
  [Fintype m] [Fintype α] [∀ j, Fintype (ι j)] [DecidableEq α] [∀ j, DecidableEq (ι j)]

/-- Global minimizer predicate for the $\ell_2$-constrained $\ell_{2,1}/\ell_{2,q}$ problem:
`xHat ≠ 0`, `‖y - A xHat‖₂ ≤ η`, and `‖xHat‖_{2,1} / ‖xHat‖_{2,q} ≤ ‖z‖_{2,1} / ‖z‖_{2,q}` for
every nonzero `z` satisfying `‖y - A z‖₂ ≤ η`. -/
def IsL2ConstrainedMin (A : Matrix m (Σ j : α, ι j) ℝ) (y : EuclideanSpace ℝ m)
    (q : ℝ≥0∞) (η : ℝ) (xHat : EuclideanSpace ℝ (Σ j : α, ι j)) : Prop :=
  xHat ≠ 0 ∧
    ‖y - Matrix.toEuclideanLin A xHat‖ ≤ η ∧
    ∀ z : EuclideanSpace ℝ (Σ j : α, ι j),
      z ≠ 0 → ‖y - Matrix.toEuclideanLin A z‖ ≤ η →
        blockLpNorm xHat 1 / blockLpNorm xHat q ≤ blockLpNorm z 1 / blockLpNorm z q

/-- Unfolding equivalence for `IsL2ConstrainedMin`. -/
theorem isL2ConstrainedMin_iff (A : Matrix m (Σ j : α, ι j) ℝ) (y : EuclideanSpace ℝ m)
    (q : ℝ≥0∞) (η : ℝ) (xHat : EuclideanSpace ℝ (Σ j : α, ι j)) :
    IsL2ConstrainedMin A y q η xHat ↔
      xHat ≠ 0 ∧
        ‖y - Matrix.toEuclideanLin A xHat‖ ≤ η ∧
        ∀ z : EuclideanSpace ℝ (Σ j : α, ι j),
          z ≠ 0 → ‖y - Matrix.toEuclideanLin A z‖ ≤ η →
            blockLpNorm xHat 1 / blockLpNorm xHat q ≤ blockLpNorm z 1 / blockLpNorm z q :=
  Iff.rfl

/-- Equivalence between `IsL2ConstrainedMin` and minimizing `blockQRatioSparsity z q` subject to
`‖y - A z‖₂ ≤ η` for `1 < q ≤ ∞`. -/
theorem isL2ConstrainedMin_iff_qRatioSparsity (A : Matrix m (Σ j : α, ι j) ℝ)
    (y : EuclideanSpace ℝ m) {q : ℝ≥0∞} (hq : 1 < q) (η : ℝ)
    (xHat : EuclideanSpace ℝ (Σ j : α, ι j)) :
    IsL2ConstrainedMin A y q η xHat ↔
      xHat ≠ 0 ∧
        ‖y - Matrix.toEuclideanLin A xHat‖ ≤ η ∧
        ∀ z : EuclideanSpace ℝ (Σ j : α, ι j),
          z ≠ 0 → ‖y - Matrix.toEuclideanLin A z‖ ≤ η →
            blockQRatioSparsity xHat q ≤ blockQRatioSparsity z q := by
  have hexp : 0 < 1 - 1 / q.toReal := Real.one_sub_inv_pos hq
  simp only [isL2ConstrainedMin_iff, blockLpNorm_one_div_eq_blockQRatioSparsity_rpow hq]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun z _ ↦ imp_congr_right fun _ ↦ ?_
  exact Real.rpow_le_rpow_iff (blockQRatioSparsity_nonneg xHat q)
    (blockQRatioSparsity_nonneg z q) hexp

/-- Noiseless recovery with `η = 0` in `IsL2ConstrainedMin` coincides with `IsNoiselessMin`. -/
theorem isL2ConstrainedMin_zero_iff_isNoiselessMin (A : Matrix m (Σ j : α, ι j) ℝ)
    (q : ℝ≥0∞) (x xHat : EuclideanSpace ℝ (Σ j : α, ι j)) :
    IsL2ConstrainedMin A (Matrix.toEuclideanLin A x) q 0 xHat ↔ IsNoiselessMin A q x xHat := by
  simp only [isL2ConstrainedMin_iff, isNoiselessMin_iff, norm_le_zero_iff, sub_eq_zero]
  refine and_congr_right fun _ ↦ and_congr eq_comm ?_
  refine forall₂_congr fun z _ ↦ ?_
  rw [eq_comm (a := Matrix.toEuclideanLin A z)]

/-- Objective function of the unconstrained $\ell_{2,1}/\ell_{2,q}$ regularized model:
`(1 / 2) * ‖y - A z‖₂^2 + λ * (‖z‖_{2,1} / ‖z‖_{2,q})`. -/
noncomputable def unconstrainedObj (A : Matrix m (Σ j : α, ι j) ℝ) (y : EuclideanSpace ℝ m)
    (q : ℝ≥0∞) (lam : ℝ) (z : EuclideanSpace ℝ (Σ j : α, ι j)) : ℝ :=
  (1 / 2 : ℝ) * ‖y - Matrix.toEuclideanLin A z‖ ^ 2 + lam * (blockLpNorm z 1 / blockLpNorm z q)

/-- Definitional equation for `unconstrainedObj`. -/
theorem unconstrainedObj_def (A : Matrix m (Σ j : α, ι j) ℝ) (y : EuclideanSpace ℝ m)
    (q : ℝ≥0∞) (lam : ℝ) (z : EuclideanSpace ℝ (Σ j : α, ι j)) :
    unconstrainedObj A y q lam z =
      (1 / 2 : ℝ) * ‖y - Matrix.toEuclideanLin A z‖ ^ 2 +
        lam * (blockLpNorm z 1 / blockLpNorm z q) :=
  rfl

/-- Global minimizer predicate for the unconstrained $\ell_{2,1}/\ell_{2,q}$ model over nonzero
vectors `z ≠ 0`. -/
def IsUnconstrainedMin (A : Matrix m (Σ j : α, ι j) ℝ) (y : EuclideanSpace ℝ m)
    (q : ℝ≥0∞) (lam : ℝ) (xHat : EuclideanSpace ℝ (Σ j : α, ι j)) : Prop :=
  xHat ≠ 0 ∧
    ∀ z : EuclideanSpace ℝ (Σ j : α, ι j),
      z ≠ 0 → unconstrainedObj A y q lam xHat ≤ unconstrainedObj A y q lam z

/-- Unfolding equivalence for `IsUnconstrainedMin`. -/
theorem isUnconstrainedMin_iff (A : Matrix m (Σ j : α, ι j) ℝ) (y : EuclideanSpace ℝ m)
    (q : ℝ≥0∞) (lam : ℝ) (xHat : EuclideanSpace ℝ (Σ j : α, ι j)) :
    IsUnconstrainedMin A y q lam xHat ↔
      xHat ≠ 0 ∧
        ∀ z : EuclideanSpace ℝ (Σ j : α, ι j),
          z ≠ 0 → unconstrainedObj A y q lam xHat ≤ unconstrainedObj A y q lam z :=
  Iff.rfl

end L2NormedMeas

section L2TopNormedMeas

variable {m α : Type*} {ι : α → Type*}
  [Fintype m] [Fintype α] [∀ j, Fintype (ι j)]
  [DecidableEq m] [DecidableEq α] [∀ j, DecidableEq (ι j)]

/-- Global minimizer predicate for the $\ell_{2,\infty}$-constrained (Dantzig-selector type)
$\ell_{2,1}/\ell_{2,q}$ problem: `xHat ≠ 0`, `‖Aᵀ (y - A xHat)‖_{2,\infty} ≤ μ`, and
`‖xHat‖_{2,1} / ‖xHat‖_{2,q} ≤ ‖z‖_{2,1} / ‖z‖_{2,q}` for every nonzero `z` satisfying
`‖Aᵀ (y - A z)‖_{2,\infty} ≤ μ`. -/
def IsL2TopConstrainedMin (A : Matrix m (Σ j : α, ι j) ℝ) (y : EuclideanSpace ℝ m)
    (q : ℝ≥0∞) (μ : ℝ) (xHat : EuclideanSpace ℝ (Σ j : α, ι j)) : Prop :=
  xHat ≠ 0 ∧
    blockLpNorm (Matrix.toEuclideanLin A.transpose (y - Matrix.toEuclideanLin A xHat)) ⊤ ≤ μ ∧
    ∀ z : EuclideanSpace ℝ (Σ j : α, ι j),
      z ≠ 0 →
        blockLpNorm (Matrix.toEuclideanLin A.transpose (y - Matrix.toEuclideanLin A z)) ⊤ ≤ μ →
          blockLpNorm xHat 1 / blockLpNorm xHat q ≤ blockLpNorm z 1 / blockLpNorm z q

/-- Unfolding equivalence for `IsL2TopConstrainedMin`. -/
theorem isL2TopConstrainedMin_iff (A : Matrix m (Σ j : α, ι j) ℝ)
    (y : EuclideanSpace ℝ m) (q : ℝ≥0∞) (μ : ℝ) (xHat : EuclideanSpace ℝ (Σ j : α, ι j)) :
    IsL2TopConstrainedMin A y q μ xHat ↔
      xHat ≠ 0 ∧
        blockLpNorm (Matrix.toEuclideanLin A.transpose (y - Matrix.toEuclideanLin A xHat)) ⊤ ≤ μ ∧
        ∀ z : EuclideanSpace ℝ (Σ j : α, ι j),
          z ≠ 0 →
            blockLpNorm (Matrix.toEuclideanLin A.transpose (y - Matrix.toEuclideanLin A z)) ⊤ ≤ μ →
              blockLpNorm xHat 1 / blockLpNorm xHat q ≤ blockLpNorm z 1 / blockLpNorm z q :=
  Iff.rfl

/-- Equivalence between `IsL2TopConstrainedMin` and minimizing `blockQRatioSparsity z q` subject
to `‖Aᵀ (y - A z)‖_{2,\infty} ≤ μ` for `1 < q ≤ ∞`. -/
theorem isL2TopConstrainedMin_iff_qRatioSparsity (A : Matrix m (Σ j : α, ι j) ℝ)
    (y : EuclideanSpace ℝ m) {q : ℝ≥0∞} (hq : 1 < q) (μ : ℝ)
    (xHat : EuclideanSpace ℝ (Σ j : α, ι j)) :
    IsL2TopConstrainedMin A y q μ xHat ↔
      xHat ≠ 0 ∧
        blockLpNorm (Matrix.toEuclideanLin A.transpose (y - Matrix.toEuclideanLin A xHat)) ⊤ ≤ μ ∧
        ∀ z : EuclideanSpace ℝ (Σ j : α, ι j),
          z ≠ 0 →
            blockLpNorm (Matrix.toEuclideanLin A.transpose (y - Matrix.toEuclideanLin A z)) ⊤ ≤ μ →
              blockQRatioSparsity xHat q ≤ blockQRatioSparsity z q := by
  have hexp : 0 < 1 - 1 / q.toReal := Real.one_sub_inv_pos hq
  simp only [isL2TopConstrainedMin_iff, blockLpNorm_one_div_eq_blockQRatioSparsity_rpow hq]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall₂_congr fun z _ ↦ imp_congr_right fun _ ↦ ?_
  exact Real.rpow_le_rpow_iff (blockQRatioSparsity_nonneg xHat q)
    (blockQRatioSparsity_nonneg z q) hexp

end L2TopNormedMeas

end OptimizationProblems

/-! ### Compressible Sparsity Thresholds and Shared Cone Inequality -/

section ThresholdsAndCone

variable {α : Type*} {ι : α → Type*} [Fintype α] [∀ j, Fintype (ι j)]

/-- Sparsity threshold `B_q(k, x) = (4 k^(1 - 1/q) + k_q(x)^(1 - 1/q)) ^ (q / (q - 1))` for
compressible recovery in constrained models. -/
noncomputable def compressibleThreshold (q : ℝ≥0∞) (k : ℕ)
    (x : EuclideanSpace ℝ (Σ j : α, ι j)) : ℝ :=
  (4 * (k : ℝ) ^ blockRatioExponent q +
    blockQRatioSparsity x q ^ blockRatioExponent q) ^ Real.qRatioExponent q

/-- Definitional equation for `compressibleThreshold`. -/
theorem compressibleThreshold_def (q : ℝ≥0∞) (k : ℕ)
    (x : EuclideanSpace ℝ (Σ j : α, ι j)) :
    compressibleThreshold q k x =
      (4 * (k : ℝ) ^ blockRatioExponent q +
        blockQRatioSparsity x q ^ blockRatioExponent q) ^ Real.qRatioExponent q :=
  rfl

/-- Nonnegativity of `compressibleThreshold q k x`. -/
theorem compressibleThreshold_nonneg (q : ℝ≥0∞) (k : ℕ)
    (x : EuclideanSpace ℝ (Σ j : α, ι j)) :
    0 ≤ compressibleThreshold q k x := by
  rw [compressibleThreshold_def]
  exact Real.rpow_nonneg
    (add_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg k) _))
      (Real.rpow_nonneg (blockQRatioSparsity_nonneg x q) _)) _

/-- Power-cancellation identity `B_q(k, x) ^ (1 - 1/q) = 4 k^(1 - 1/q) + k_q(x)^(1 - 1/q)` for
`1 < q ≤ ∞`. -/
theorem compressibleThreshold_rpow {q : ℝ≥0∞} (hq : 1 < q) (k : ℕ)
    (x : EuclideanSpace ℝ (Σ j : α, ι j)) :
    compressibleThreshold q k x ^ blockRatioExponent q =
      4 * (k : ℝ) ^ blockRatioExponent q + blockQRatioSparsity x q ^ blockRatioExponent q := by
  have hnonneg :
      0 ≤ 4 * (k : ℝ) ^ blockRatioExponent q + blockQRatioSparsity x q ^ blockRatioExponent q :=
    add_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg k) _))
      (Real.rpow_nonneg (blockQRatioSparsity_nonneg x q) _)
  rw [compressibleThreshold_def, ← Real.rpow_mul hnonneg,
    qRatioExponent_mul_blockRatioExponent hq, Real.rpow_one]

/-- Lower bound `1 ≤ compressibleThreshold q k x` whenever `x ≠ 0` and `1 < q`. -/
theorem one_le_compressibleThreshold {q : ℝ≥0∞} (hq : 1 < q) (k : ℕ)
    {x : EuclideanSpace ℝ (Σ j : α, ι j)} (hx : x ≠ 0) :
    1 ≤ compressibleThreshold q k x := by
  have h1 : 1 ≤ blockQRatioSparsity x q := one_le_blockQRatioSparsity hx q
  have hexp_pos : 0 < blockRatioExponent q := blockRatioExponent_pos hq
  have hbase :
      1 ≤ 4 * (k : ℝ) ^ blockRatioExponent q + blockQRatioSparsity x q ^ blockRatioExponent q := by
    have hk_nonneg : 0 ≤ 4 * (k : ℝ) ^ blockRatioExponent q :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg k) _)
    linarith [Real.one_le_rpow h1 hexp_pos.le]
  exact Real.one_le_rpow hbase (Real.qRatioExponent_pos hq).le

/-- Sparsity threshold
`B_{κ, q}(k, x) = (4 k^(1 - 1/q) / (1 - κ) + k_q(x)^(1 - 1/q) / (1 - κ)) ^ (q / (q - 1))`
for compressible recovery in the unconstrained model. -/
noncomputable def unconstrainedCompressibleThreshold (κ : ℝ) (q : ℝ≥0∞) (k : ℕ)
    (x : EuclideanSpace ℝ (Σ j : α, ι j)) : ℝ :=
  (4 * (k : ℝ) ^ blockRatioExponent q / (1 - κ) +
    blockQRatioSparsity x q ^ blockRatioExponent q / (1 - κ)) ^ Real.qRatioExponent q

/-- Definitional equation for `unconstrainedCompressibleThreshold`. -/
theorem unconstrainedCompressibleThreshold_def (κ : ℝ) (q : ℝ≥0∞) (k : ℕ)
    (x : EuclideanSpace ℝ (Σ j : α, ι j)) :
    unconstrainedCompressibleThreshold κ q k x =
      (4 * (k : ℝ) ^ blockRatioExponent q / (1 - κ) +
        blockQRatioSparsity x q ^ blockRatioExponent q / (1 - κ)) ^ Real.qRatioExponent q :=
  rfl

/-- Power-cancellation identity
`B_{κ, q}(k, x) ^ (1 - 1/q) = 4 k^(1 - 1/q) / (1 - κ) + k_q(x)^(1 - 1/q) / (1 - κ)` for
`1 < q ≤ ∞` and `κ < 1`. -/
theorem unconstrainedCompressibleThreshold_rpow {κ : ℝ} (hκ : κ < 1) {q : ℝ≥0∞} (hq : 1 < q)
    (k : ℕ) (x : EuclideanSpace ℝ (Σ j : α, ι j)) :
    unconstrainedCompressibleThreshold κ q k x ^ blockRatioExponent q =
      4 * (k : ℝ) ^ blockRatioExponent q / (1 - κ) +
        blockQRatioSparsity x q ^ blockRatioExponent q / (1 - κ) := by
  have h1κ : 0 < 1 - κ := sub_pos.mpr hκ
  have hnonneg :
      0 ≤ 4 * (k : ℝ) ^ blockRatioExponent q / (1 - κ) +
        blockQRatioSparsity x q ^ blockRatioExponent q / (1 - κ) :=
    add_nonneg
      (div_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg (Nat.cast_nonneg k) _)) h1κ.le)
      (div_nonneg (Real.rpow_nonneg (blockQRatioSparsity_nonneg x q) _) h1κ.le)
  rw [unconstrainedCompressibleThreshold_def, ← Real.rpow_mul hnonneg,
    qRatioExponent_mul_blockRatioExponent hq, Real.rpow_one]

/-- Shared block-splitting cone inequality: if `1 < q`, `x ≠ 0`, `S.card ≤ k`,
`‖x_{Sᶜ}‖_{2,1} = ‖x - xK‖_{2,1}`, `x + h ≠ 0`, and
`‖x + h‖_{2,1} / ‖x + h‖_{2,q} ≤ κ * (‖h‖_{2,1} / ‖x + h‖_{2,q}) + ‖x‖_{2,1} / ‖x‖_{2,q}`, then
`(1 - κ) * ‖h‖_{2,1} ≤`
`(2 * k^(1 - 1/q) + k_q(x)^(1 - 1/q)) * ‖h‖_{2,q} + 2 * ‖x - xK‖_{2,1}`. -/
theorem blockLpNorm_sub_le_cone_of_ratio_le [DecidableEq α] {q : ℝ≥0∞} (hq : 1 < q)
    {x h xK : EuclideanSpace ℝ (Σ j : α, ι j)} (hx : x ≠ 0) (hxh : x + h ≠ 0)
    {S : Finset α} {k : ℕ} (hS : S.card ≤ k)
    (hSc : blockLpNorm (blockRestrict Sᶜ x) 1 = blockLpNorm (x - xK) 1)
    {κ : ℝ} (hratio : blockLpNorm (x + h) 1 / blockLpNorm (x + h) q ≤
      κ * (blockLpNorm h 1 / blockLpNorm (x + h) q) + blockLpNorm x 1 / blockLpNorm x q) :
    (1 - κ) * blockLpNorm h 1 ≤
      (2 * (k : ℝ) ^ blockRatioExponent q + blockQRatioSparsity x q ^ blockRatioExponent q) *
        blockLpNorm h q + 2 * blockLpNorm (x - xK) 1 := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hx_pos : 0 < blockLpNorm x q := (blockLpNorm_pos_iff hq0 x).mpr hx
  have hxh_pos : 0 < blockLpNorm (x + h) q := (blockLpNorm_pos_iff hq0 (x + h)).mpr hxh
  have hmul :
      blockLpNorm (x + h) 1 ≤
        κ * blockLpNorm h 1 + (blockLpNorm x 1 / blockLpNorm x q) * blockLpNorm (x + h) q := by
    have h := mul_le_mul_of_nonneg_right hratio hxh_pos.le
    rw [div_mul_cancel₀ _ hxh_pos.ne', add_mul, mul_assoc, div_mul_cancel₀ _ hxh_pos.ne'] at h
    exact h
  have hkq :
      blockLpNorm x 1 / blockLpNorm x q = blockQRatioSparsity x q ^ blockRatioExponent q := by
    rw [blockRatioExponent_eq]
    exact blockLpNorm_one_div_eq_blockQRatioSparsity_rpow hq x
  have htri_q : blockLpNorm (x + h) q ≤ blockLpNorm x q + blockLpNorm h q :=
    blockLpNorm_add_le hq.le x h
  have hmul2 :
      blockLpNorm (x + h) 1 ≤
        κ * blockLpNorm h 1 + blockLpNorm x 1 +
          blockQRatioSparsity x q ^ blockRatioExponent q * blockLpNorm h q := by
    calc blockLpNorm (x + h) 1
        ≤ κ * blockLpNorm h 1 + (blockLpNorm x 1 / blockLpNorm x q) * blockLpNorm (x + h) q := hmul
      _ ≤ κ * blockLpNorm h 1 + (blockLpNorm x 1 / blockLpNorm x q) *
            (blockLpNorm x q + blockLpNorm h q) := by
          gcongr
          exact div_nonneg (blockLpNorm_nonneg x 1) (blockLpNorm_nonneg x q)
      _ = κ * blockLpNorm h 1 + blockLpNorm x 1 +
            (blockLpNorm x 1 / blockLpNorm x q) * blockLpNorm h q := by
          rw [mul_add, div_mul_cancel₀ _ hx_pos.ne']
          ring
      _ = κ * blockLpNorm h 1 + blockLpNorm x 1 +
            blockQRatioSparsity x q ^ blockRatioExponent q * blockLpNorm h q := by
          rw [hkq]
  have hsplit_xh :
      blockLpNorm (x + h) 1 =
        blockLpNorm (blockRestrict S (x + h)) 1 + blockLpNorm (blockRestrict Sᶜ (x + h)) 1 :=
    (blockLpNorm_blockRestrict_add_compl S (x + h)).symm
  have hsplit_x :
      blockLpNorm x 1 = blockLpNorm (blockRestrict S x) 1 + blockLpNorm (blockRestrict Sᶜ x) 1 :=
    (blockLpNorm_blockRestrict_add_compl S x).symm
  have hsplit_h :
      blockLpNorm h 1 = blockLpNorm (blockRestrict S h) 1 + blockLpNorm (blockRestrict Sᶜ h) 1 :=
    (blockLpNorm_blockRestrict_add_compl S h).symm
  have hlow_S :
      blockLpNorm (blockRestrict S x) 1 - blockLpNorm (blockRestrict S h) 1 ≤
        blockLpNorm (blockRestrict S (x + h)) 1 := by
    have htri :=
      blockLpNorm_add_le le_rfl (blockRestrict S x + blockRestrict S h) (-blockRestrict S h)
    rw [add_neg_cancel_right, blockLpNorm_neg] at htri
    rw [blockRestrict_add]
    linarith
  have hlow_Sc :
      blockLpNorm (blockRestrict Sᶜ h) 1 - blockLpNorm (blockRestrict Sᶜ x) 1 ≤
        blockLpNorm (blockRestrict Sᶜ (x + h)) 1 := by
    have htri :=
      blockLpNorm_add_le le_rfl (blockRestrict Sᶜ h + blockRestrict Sᶜ x) (-blockRestrict Sᶜ x)
    rw [add_neg_cancel_right, blockLpNorm_neg,
      add_comm (blockRestrict Sᶜ h) (blockRestrict Sᶜ x)] at htri
    rw [blockRestrict_add]
    linarith
  have hSc_le :
      blockLpNorm (blockRestrict Sᶜ h) 1 ≤
        blockLpNorm (blockRestrict S h) 1 + 2 * blockLpNorm (blockRestrict Sᶜ x) 1 +
          κ * blockLpNorm h 1 +
          blockQRatioSparsity x q ^ blockRatioExponent q * blockLpNorm h q := by
    linarith
  have hS_holder :
      blockLpNorm (blockRestrict S h) 1 ≤ (k : ℝ) ^ blockRatioExponent q * blockLpNorm h q := by
    have hsub : blockSupport (blockRestrict S h) ⊆ S := blockSupport_blockRestrict_subset S h
    have h1 := blockLpNorm_one_le_card_rpow_mul_blockLpNorm_of_subset hq.le (blockRestrict S h) hsub
    have h2 : (S.card : ℝ) ^ (1 - 1 / q.toReal) ≤ (k : ℝ) ^ blockRatioExponent q := by
      rw [blockRatioExponent_eq]
      exact Real.rpow_le_rpow (Nat.cast_nonneg S.card) (Nat.cast_le.mpr hS)
        (Real.one_sub_inv_pos hq).le
    have h3 : blockLpNorm (blockRestrict S h) q ≤ blockLpNorm h q :=
      blockLpNorm_blockRestrict_le hq.le S h
    calc blockLpNorm (blockRestrict S h) 1
        ≤ (S.card : ℝ) ^ (1 - 1 / q.toReal) * blockLpNorm (blockRestrict S h) q := h1
      _ ≤ (k : ℝ) ^ blockRatioExponent q * blockLpNorm h q :=
          mul_le_mul h2 h3 (blockLpNorm_nonneg _ q) (Real.rpow_nonneg (Nat.cast_nonneg k) _)
  rw [hSc] at hSc_le
  linarith

end ThresholdsAndCone

end Papers.arxiv_2103_07145
