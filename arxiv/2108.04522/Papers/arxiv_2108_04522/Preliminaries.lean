module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Kömbe, S. Bakım, R. Tellioğlu Balekoğlu,
   "Several Weighted Hardy, Hardy-Sobolev-Maz'ya and Related Inequalities", arXiv:2108.04522 (v1),
   https://arxiv.org/abs/2108.04522. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Distribution.TestFunction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import PaperLib.Analysis.Sobolev.Hardy.Radial
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Distribution.TestFunction.Approximation
import TauCeti.Analysis.Distribution.TestFunction.Divergence
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Preliminaries: Euclidean Domains, Lindqvist Convexity, Divergence, and Maz'ya's Inequality

This module establishes the foundational geometric domains, vector inequalities, integration by
parts identities, distributional divergence pairings, and Maz'ya's inequality in Lean with standard
axioms for `arXiv:2108.04522v1`.

## Main declarations

* `Papers.arxiv_2108_04522.firstOrthant`, `Papers.arxiv_2108_04522.upperHalfSpace`,
  `Papers.arxiv_2108_04522.orthantBall`, `Papers.arxiv_2108_04522.halfSpaceBall`:
  canonical open Euclidean domains `ℝ_*^n`, `ℝ_+^n`, `B_R ∩ ℝ_*^n`, and `B_R ∩ ℝ_+^n`.
* `Papers.arxiv_2108_04522.coordProd`, `Papers.arxiv_2108_04522.invPowSum`,
  `Papers.arxiv_2108_04522.lastTwoSqSum`:
  coordinate product `x_1 ⋯ x_n`, inverse `p`-power sum `∑_i 1 / x_i^p`, and two-variable squared
  sum `x_{n-1}^2 + x_n^2`, together with positivity, smoothness, and gradient formulas.
* `Papers.arxiv_2108_04522.lindqvist_norm_add_rpow_ge`:
  Lindqvist's superquadratic `p`-convexity inequality for `2 ≤ p` on any real inner product space.
* `Papers.arxiv_2108_04522.setIntegral_mul_trace_fderiv_eq_neg_setIntegral_inner_gradient`,
  `Papers.arxiv_2108_04522.hasGradientAt_abs_rpow`:
  integration by parts on open domains for compactly supported `C¹` functions and the smooth
  chain rule for `x ↦ |ψ x| ^ p` (`1 < p`).
* `Papers.arxiv_2108_04522.HasNonnegNegDistributionalDiv`:
  nonnegativity of `-div V` in the sense of distributions on `Ω`, bridged from classical `C¹`
  divergence and extended to nonnegative compactly supported `C¹` test weights via convolution.
* `Papers.arxiv_2108_04522.integrable_abs_rpow_div_sqrt_lastTwoSqSum`,
  `Papers.arxiv_2108_04522.mazya_inequality`:
  integrability and Maz'ya's inequality with constant `1 / (2 * p) ^ p` for `2 ≤ n` and `1 < p`.

## Source correspondence

* `main.tex`:
  * Abstract & Sections 1–4 domain definitions (`ℝ_*^n`, `ℝ_+^n`, `B_R ∩ ℝ_*^n`, `B_R ∩ ℝ_+^n`):
    `firstOrthant`, `upperHalfSpace`, `orthantBall`, `halfSpaceBall`, `coordProd`, `invPowSum`,
    `lastTwoSqSum`.
  * Section 1, Equation `(1.3)` (Maz'ya's inequality):
    `integrable_abs_rpow_div_sqrt_lastTwoSqSum`, `mazya_inequality`,
    `mazya_inequality_testFunction`.
  * Section 3, Equation `(3.4)` (Lindqvist's inequality):
    `lindqvist_norm_add_rpow_ge`.
  * Sections 3–4 distributional divergence hypothesis (`-div(...) ≥ 0` in the sense of
    distributions): `HasNonnegNegDistributionalDiv`,
    `hasNonnegNegDistributionalDiv_of_trace_fderiv_nonpos`,
    `HasNonnegNegDistributionalDiv.setIntegral_inner_gradient_nonneg_of_contDiff`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2108_04522

open Filter InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace
open scoped Convolution Distributions ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### Canonical Euclidean Domains and Coordinate Weights -/

/-- The open first orthant `ℝ_*^n = {x ∈ ℝ^n | ∀ i, 0 < x_i}` in `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def firstOrthant (n : ℕ) : Opens (EuclideanSpace ℝ (Fin n)) where
  carrier := {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, 0 < x i}
  is_open' := by
    have heq : {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, 0 < x i} =
        ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | (0 : ℝ) < x i} := by ext x; simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

/-- Unfolding identity for `firstOrthant`. -/
theorem firstOrthant_def (n : ℕ) :
    (firstOrthant n : Set (EuclideanSpace ℝ (Fin n))) =
      {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, 0 < x i} := rfl

/-- Membership characterization for `firstOrthant`. -/
@[simp, grind =] theorem mem_firstOrthant_iff {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ firstOrthant n ↔ ∀ i : Fin n, 0 < x i := Iff.rfl

/-- Carrier set of `firstOrthant`. -/
@[simp, grind =] theorem coe_firstOrthant (n : ℕ) :
    (firstOrthant n : Set (EuclideanSpace ℝ (Fin n))) = {x | ∀ i : Fin n, 0 < x i} := rfl

/-- The open upper half-space `ℝ_+^n = {x ∈ ℝ^n | 0 < x_n}` in `EuclideanSpace ℝ (Fin n)` for
`[NeZero n]`, where the last coordinate is indexed by `⟨n - 1, _⟩ : Fin n`. -/
@[expose] def upperHalfSpace (n : ℕ) [NeZero n] : Opens (EuclideanSpace ℝ (Fin n)) where
  carrier := {x : EuclideanSpace ℝ (Fin n) | 0 < x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩}
  is_open' := isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ)
    (⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ : Fin n)).continuous

/-- Unfolding identity for `upperHalfSpace`. -/
theorem upperHalfSpace_def (n : ℕ) [NeZero n] :
    (upperHalfSpace n : Set (EuclideanSpace ℝ (Fin n))) =
      {x : EuclideanSpace ℝ (Fin n) |
        0 < x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩} := rfl

/-- Membership characterization for `upperHalfSpace`. -/
@[simp, grind =] theorem mem_upperHalfSpace_iff {n : ℕ} [NeZero n]
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ upperHalfSpace n ↔ 0 < x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ := Iff.rfl

/-- Carrier set of `upperHalfSpace`. -/
@[simp, grind =] theorem coe_upperHalfSpace (n : ℕ) [NeZero n] :
    (upperHalfSpace n : Set (EuclideanSpace ℝ (Fin n))) =
      {x | 0 < x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩} := rfl

/-- The open first orthant is contained in the open upper half-space when `[NeZero n]`. -/
theorem firstOrthant_le_upperHalfSpace (n : ℕ) [NeZero n] :
    firstOrthant n ≤ upperHalfSpace n :=
  fun _ hx ↦ hx ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩

/-- The intersected open ball `B_R ∩ ℝ_*^n` in the first orthant. -/
@[expose] def orthantBall (n : ℕ) (R : ℝ) : Opens (EuclideanSpace ℝ (Fin n)) where
  carrier := Metric.ball 0 R ∩ firstOrthant n
  is_open' := Metric.isOpen_ball.inter (firstOrthant n).isOpen

/-- Unfolding identity for `orthantBall`. -/
theorem orthantBall_def (n : ℕ) (R : ℝ) :
    (orthantBall n R : Set (EuclideanSpace ℝ (Fin n))) =
      Metric.ball 0 R ∩ (firstOrthant n : Set (EuclideanSpace ℝ (Fin n))) := rfl

/-- Membership characterization for `orthantBall`. -/
@[simp, grind =] theorem mem_orthantBall_iff {n : ℕ} {R : ℝ} (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ orthantBall n R ↔ ‖x‖ < R ∧ ∀ i : Fin n, 0 < x i := by
  simp [orthantBall, Metric.mem_ball, dist_zero_right]

/-- Carrier set of `orthantBall`. -/
@[simp, grind =] theorem coe_orthantBall (n : ℕ) (R : ℝ) :
    (orthantBall n R : Set (EuclideanSpace ℝ (Fin n))) =
      Metric.ball 0 R ∩ (firstOrthant n : Set (EuclideanSpace ℝ (Fin n))) := rfl

/-- `orthantBall n R` is an open subset of `firstOrthant n`. -/
theorem orthantBall_le_firstOrthant (n : ℕ) (R : ℝ) :
    orthantBall n R ≤ firstOrthant n := Set.inter_subset_right

/-- `orthantBall n R` is bounded in `EuclideanSpace ℝ (Fin n)`. -/
theorem isBounded_orthantBall (n : ℕ) (R : ℝ) :
    Bornology.IsBounded (orthantBall n R : Set (EuclideanSpace ℝ (Fin n))) :=
  Metric.isBounded_ball.subset Set.inter_subset_left

/-- The intersected open ball `B_R ∩ ℝ_+^n` in the upper half-space. -/
@[expose] def halfSpaceBall (n : ℕ) [NeZero n] (R : ℝ) : Opens (EuclideanSpace ℝ (Fin n)) where
  carrier := Metric.ball 0 R ∩ upperHalfSpace n
  is_open' := Metric.isOpen_ball.inter (upperHalfSpace n).isOpen

/-- Unfolding identity for `halfSpaceBall`. -/
theorem halfSpaceBall_def (n : ℕ) [NeZero n] (R : ℝ) :
    (halfSpaceBall n R : Set (EuclideanSpace ℝ (Fin n))) =
      Metric.ball 0 R ∩ (upperHalfSpace n : Set (EuclideanSpace ℝ (Fin n))) := rfl

/-- Membership characterization for `halfSpaceBall`. -/
@[simp, grind =] theorem mem_halfSpaceBall_iff {n : ℕ} [NeZero n] {R : ℝ}
    (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ halfSpaceBall n R ↔
      ‖x‖ < R ∧ 0 < x ⟨n - 1, Nat.sub_lt (NeZero.pos n) zero_lt_one⟩ := by
  simp [halfSpaceBall, Metric.mem_ball, dist_zero_right]

/-- Carrier set of `halfSpaceBall`. -/
@[simp, grind =] theorem coe_halfSpaceBall (n : ℕ) [NeZero n] (R : ℝ) :
    (halfSpaceBall n R : Set (EuclideanSpace ℝ (Fin n))) =
      Metric.ball 0 R ∩ (upperHalfSpace n : Set (EuclideanSpace ℝ (Fin n))) := rfl

/-- `halfSpaceBall n R` is an open subset of `upperHalfSpace n`. -/
theorem halfSpaceBall_le_upperHalfSpace (n : ℕ) [NeZero n] (R : ℝ) :
    halfSpaceBall n R ≤ upperHalfSpace n := Set.inter_subset_right

/-- `halfSpaceBall n R` is bounded in `EuclideanSpace ℝ (Fin n)`. -/
theorem isBounded_halfSpaceBall (n : ℕ) [NeZero n] (R : ℝ) :
    Bornology.IsBounded (halfSpaceBall n R : Set (EuclideanSpace ℝ (Fin n))) :=
  Metric.isBounded_ball.subset Set.inter_subset_left

/-- Coordinate product `x_1 x_2 ⋯ x_n` on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def coordProd {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : ℝ := ∏ i : Fin n, x i

/-- Unfolding identity for `coordProd`. -/
theorem coordProd_def {n : ℕ} :
    (coordProd : EuclideanSpace ℝ (Fin n) → ℝ) = fun x ↦ ∏ i : Fin n, x i := rfl

/-- Pointwise evaluation formula for `coordProd`. -/
@[simp, grind =] theorem coordProd_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    coordProd x = ∏ i : Fin n, x i := rfl

/-- On the open first orthant, `coordProd x` is strictly positive. -/
theorem coordProd_pos_of_mem_firstOrthant {n : ℕ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ firstOrthant n) : 0 < coordProd x := Finset.prod_pos fun i _ ↦ hx i

/-- Smoothness of `coordProd` on all of `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_coordProd {n : ℕ} :
    ContDiff ℝ (⊤ : ℕ∞) (coordProd : EuclideanSpace ℝ (Fin n) → ℝ) :=
  contDiff_prod fun i _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff

/-- Smoothness of `x ↦ coordProd x ^ α` on the open first orthant. -/
theorem contDiffOn_coordProd_rpow {n : ℕ} (α : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin n) ↦ coordProd x ^ α) (firstOrthant n) :=
  fun _ hx ↦ (contDiff_coordProd.contDiffAt.rpow_const_of_ne
    (coordProd_pos_of_mem_firstOrthant hx).ne').contDiffWithinAt

/-- Smoothness of `x ↦ coordProd x ^ α` at any point of the open first orthant. -/
theorem contDiffAt_coordProd_rpow {n : ℕ} (α : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ firstOrthant n) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun y : EuclideanSpace ℝ (Fin n) ↦ coordProd y ^ α) x :=
  contDiff_coordProd.contDiffAt.rpow_const_of_ne (coordProd_pos_of_mem_firstOrthant hx).ne'

/-- Sum of inverse `p`-th coordinate powers `∑_{i=1}^n 1 / x_i^p` on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] def invPowSum {n : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, 1 / x i ^ p

/-- Unfolding identity for `invPowSum`. -/
theorem invPowSum_def {n : ℕ} (p : ℝ) :
    (invPowSum p : EuclideanSpace ℝ (Fin n) → ℝ) = fun x ↦ ∑ i : Fin n, 1 / x i ^ p := rfl

/-- Pointwise evaluation formula for `invPowSum`. -/
@[simp, grind =] theorem invPowSum_apply {n : ℕ} (p : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    invPowSum p x = ∑ i : Fin n, 1 / x i ^ p := rfl

/-- On the open first orthant, `invPowSum p x = ∑ i, x i ^ (-p)`. -/
theorem invPowSum_eq_sum_rpow_neg {n : ℕ} (p : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ firstOrthant n) : invPowSum p x = ∑ i : Fin n, x i ^ (-p) :=
  Finset.sum_congr rfl fun i _ ↦ by rw [one_div, Real.rpow_neg (hx i).le]

/-- On the open first orthant, `invPowSum p x` is nonnegative. -/
theorem invPowSum_nonneg_of_mem_firstOrthant {n : ℕ} (p : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ firstOrthant n) : 0 ≤ invPowSum p x :=
  Finset.sum_nonneg fun i _ ↦ by have := hx i; positivity

/-- Sum of squares of the last two coordinates `x_{n-1}^2 + x_n^2` for `2 ≤ n`. -/
@[expose] def lastTwoSqSum {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  x ⟨n - 2, by omega⟩ ^ 2 + x ⟨n - 1, by omega⟩ ^ 2

/-- Unfolding identity for `lastTwoSqSum`. -/
theorem lastTwoSqSum_def {n : ℕ} (hn : 2 ≤ n) :
    lastTwoSqSum hn = fun x : EuclideanSpace ℝ (Fin n) ↦
      x ⟨n - 2, by omega⟩ ^ 2 + x ⟨n - 1, by omega⟩ ^ 2 := rfl

/-- Pointwise evaluation formula for `lastTwoSqSum`. -/
@[simp, grind =] theorem lastTwoSqSum_apply {n : ℕ} (hn : 2 ≤ n)
    (x : EuclideanSpace ℝ (Fin n)) :
    lastTwoSqSum hn x = x ⟨n - 2, by omega⟩ ^ 2 + x ⟨n - 1, by omega⟩ ^ 2 := rfl

/-- `lastTwoSqSum hn x` is nonnegative everywhere. -/
theorem lastTwoSqSum_nonneg {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ lastTwoSqSum hn x := by rw [lastTwoSqSum_apply]; positivity

/-- On the open upper half-space, `lastTwoSqSum hn x` is strictly positive. -/
theorem lastTwoSqSum_pos_of_mem_upperHalfSpace {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ upperHalfSpace n) : 0 < lastTwoSqSum hn x := by
  rw [mem_upperHalfSpace_iff] at hx
  rw [lastTwoSqSum_apply]
  linarith [sq_pos_of_pos hx, sq_nonneg (x ⟨n - 2, by omega⟩)]

/-- For `2 ≤ n`, `x_{n-1}^2 + x_n^2 ≤ ‖x‖ ^ 2` for every `x : EuclideanSpace ℝ (Fin n)`. -/
theorem lastTwoSqSum_le_norm_sq {n : ℕ} (hn : 2 ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    lastTwoSqSum hn x ≤ ‖x‖ ^ 2 := by
  let i₁ : Fin n := ⟨n - 2, by omega⟩
  let i₂ : Fin n := ⟨n - 1, by omega⟩
  have hne : i₁ ≠ i₂ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [i₁, i₂] at hv; omega
  rw [show lastTwoSqSum hn x = ∑ i ∈ ({i₁, i₂} : Finset (Fin n)), x i ^ 2 by
      rw [Finset.sum_pair hne, lastTwoSqSum_apply], EuclideanSpace.norm_sq_eq]
  refine (Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg (x i)).trans_eq ?_
  exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]

/-- Smoothness of `lastTwoSqSum hn` on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_lastTwoSqSum {n : ℕ} (hn : 2 ≤ n) :
    ContDiff ℝ (⊤ : ℕ∞) (lastTwoSqSum hn) :=
  ((EuclideanSpace.proj (𝕜 := ℝ) (⟨n - 2, by omega⟩ : Fin n)).contDiff.pow 2).add
    ((EuclideanSpace.proj (𝕜 := ℝ) (⟨n - 1, by omega⟩ : Fin n)).contDiff.pow 2)

/-- Fréchet derivative of `coordProd` at any point `x : EuclideanSpace ℝ (Fin n)`. -/
theorem hasFDerivAt_coordProd {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt coordProd
      (∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, x j) • EuclideanSpace.proj (𝕜 := ℝ) i) x := by
  simpa [coordProd_def] using
    HasFDerivAt.finsetProd (u := Finset.univ) (g := fun i (y : EuclideanSpace ℝ (Fin n)) ↦ y i)
      (g' := fun i ↦ EuclideanSpace.proj (𝕜 := ℝ) i)
      fun i _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt

/-- Gradient of `x ↦ coordProd x ^ α` at any point `x` in the open first orthant. -/
theorem hasGradientAt_coordProd_rpow {n : ℕ} (α : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ firstOrthant n) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin n) ↦ coordProd y ^ α)
      ((α * coordProd x ^ α) • ∑ i : Fin n, (x i)⁻¹ • EuclideanSpace.single i 1) x := by
  have hpos : 0 < coordProd x := coordProd_pos_of_mem_firstOrthant hx
  rw [hasGradientAt_iff_hasFDerivAt]
  refine ((hasFDerivAt_coordProd x).rpow_const (p := α) (Or.inl hpos.ne')).congr_fderiv ?_
  ext v
  simp only [toDual_apply_apply, FunLike.coe_smul, FunLike.coe_sum,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul, real_inner_smul_left, sum_inner,
    EuclideanSpace.proj, PiLp.proj_apply, EuclideanSpace.inner_single_left, RCLike.conj_to_real,
    one_mul]
  have hprod_eq (i : Fin n) : ∏ j ∈ Finset.univ.erase i, x j = coordProd x * (x i)⁻¹ := by
    have hmul := Finset.mul_prod_erase Finset.univ (fun j ↦ x j) (Finset.mem_univ i)
    rw [coordProd_apply, ← hmul, mul_comm (x i), mul_assoc, mul_inv_cancel₀ (hx i).ne', mul_one]
  have hrpow : coordProd x ^ (α - 1) * coordProd x = coordProd x ^ α := by
    rw [← Real.rpow_add_one hpos.ne']; congr 1; ring
  calc α * coordProd x ^ (α - 1) * ∑ i : Fin n, (∏ j ∈ Finset.univ.erase i, x j) * v i
      = α * coordProd x ^ (α - 1) * ∑ i : Fin n, coordProd x * ((x i)⁻¹ * v i) := by
        congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hprod_eq i]; ring
    _ = α * (coordProd x ^ (α - 1) * coordProd x) * ∑ i : Fin n, (x i)⁻¹ * v i := by
        rw [← Finset.mul_sum]; ring
    _ = α * coordProd x ^ α * ∑ i : Fin n, (x i)⁻¹ * v i := by rw [hrpow]

/-- Pointwise gradient formula for `x ↦ coordProd x ^ α` on the open first orthant. -/
theorem gradient_coordProd_rpow {n : ℕ} (α : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ firstOrthant n) :
    ∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ coordProd y ^ α) x =
      (α * coordProd x ^ α) • ∑ i : Fin n, (x i)⁻¹ • EuclideanSpace.single i 1 :=
  (hasGradientAt_coordProd_rpow α hx).gradient

/-! ### Lindqvist Superquadratic `p`-Convexity Inequality -/

private lemma one_le_two_rpow_sub_one {p : ℝ} (hp : 2 ≤ p) : 1 ≤ (2 : ℝ) ^ (p - 1) - 1 := by
  have : (2 : ℝ) ≤ (2 : ℝ) ^ (p - 1) := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ (p - 1) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  linarith

private lemma two_rpow_le_mul_two_rpow_sub_one {p : ℝ} (hp : 2 ≤ p) :
    (2 : ℝ) ^ (p - 1) ≤ p * ((2 : ℝ) ^ (p - 1) - 1) := by
  let φ : ℝ → ℝ := fun q ↦ (q - 1) * (2 : ℝ) ^ (q - 1) - q
  suffices hφ : 0 ≤ φ p by dsimp [φ] at hφ; linarith
  rcases eq_or_lt_of_le hp with rfl | hgt
  · dsimp [φ]; norm_num
  · have hφ2 : φ 2 = 0 := by dsimp [φ]; norm_num
    have hd (q : ℝ) : HasDerivAt φ
        ((2 : ℝ) ^ (q - 1) + (q - 1) * ((2 : ℝ) ^ (q - 1) * Real.log 2) - 1) q := by
      have h1 : HasDerivAt (fun r : ℝ ↦ r - 1) 1 q := (hasDerivAt_id q).sub_const 1
      have h2 : HasDerivAt (fun r : ℝ ↦ (2 : ℝ) ^ (r - 1)) ((2 : ℝ) ^ (q - 1) * Real.log 2) q := by
        refine (((Real.hasStrictDerivAt_const_rpow zero_lt_two
          (q - 1)).hasDerivAt.comp q h1).congr_deriv ?_)
        ring
      exact ((h1.mul h2).sub (hasDerivAt_id q)).congr_deriv (by ring)
    obtain ⟨c, ⟨hc2, _⟩, hc⟩ := exists_hasDerivAt_eq_slope φ _ hgt
      (fun q _ ↦ (hd q).continuousAt.continuousWithinAt) fun q _ ↦ hd q
    have h2pow : 1 ≤ (2 : ℝ) ^ (c - 1) - 1 := one_le_two_rpow_sub_one hc2.le
    have hlog : 0 ≤ (c - 1) * ((2 : ℝ) ^ (c - 1) * Real.log 2) :=
      mul_nonneg (by linarith) (mul_nonneg (by positivity) (Real.log_nonneg one_le_two))
    have hslope_pos : 0 < (φ p - φ 2) / (p - 2) := by linarith
    rw [hφ2, sub_zero, div_pos_iff_of_pos_right (sub_pos.mpr hgt)] at hslope_pos
    exact hslope_pos.le

private lemma rpow_sub_one_le_mul_sub_add_one {p c : ℝ} (hp : 2 ≤ p) (hc : 2 ≤ c) :
    c ^ (p - 1) ≤ ((2 : ℝ) ^ (p - 1) - 1) * ((c - 1) ^ (p - 1) + 1) := by
  have h2p : (2 : ℝ) ≤ (2 : ℝ) ^ (p - 1) := by
    calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ (2 : ℝ) ^ (p - 1) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
  let k : ℝ → ℝ := fun u ↦ ((2 : ℝ) ^ (p - 1) - 1) * ((u - 1) ^ (p - 1) + 1) - u ^ (p - 1)
  have hk2 : 0 ≤ k 2 := by
    dsimp [k]; rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.one_rpow]; linarith
  rcases eq_or_lt_of_le hc with rfl | hgt
  · dsimp [k] at hk2; linarith
  · have hd (u : ℝ) (hu : 2 ≤ u) :
        HasDerivAt k (((2 : ℝ) ^ (p - 1) - 1) * ((p - 1) * (u - 1) ^ (p - 2)) -
          (p - 1) * u ^ (p - 2)) u := by
      have hu1 : 0 < u - 1 := by linarith
      have hu0 : 0 < u := by linarith
      have hd1 : HasDerivAt (fun r : ℝ ↦ (r - 1) ^ (p - 1) + 1)
          ((p - 1) * (u - 1) ^ (p - 2)) u := by
        refine ((((hasDerivAt_id u).sub_const 1).rpow_const (p := p - 1)
          (Or.inl hu1.ne')).add_const 1).congr_deriv ?_
        rw [show p - 1 - 1 = p - 2 by ring]; simp
      have hd2 : HasDerivAt (fun r : ℝ ↦ r ^ (p - 1)) ((p - 1) * u ^ (p - 2)) u := by
        refine (Real.hasDerivAt_rpow_const (x := u) (p := p - 1)
          (Or.inl hu0.ne')).congr_deriv ?_
        rw [show p - 1 - 1 = p - 2 by ring]
      exact (hd1.const_mul _).sub hd2
    obtain ⟨ξ, ⟨hξ2, _⟩, hξ⟩ := exists_hasDerivAt_eq_slope k _ hgt
      (fun u hu ↦ (hd u hu.1).continuousAt.continuousWithinAt) fun u hu ↦ hd u hu.1.le
    have hξ0 : 0 < ξ := by linarith
    have hξ1 : 0 < ξ - 1 := by linarith
    have hratio : 1 / 2 ≤ (ξ - 1) / ξ := by rw [div_le_div_iff₀ zero_lt_two hξ0]; linarith
    have hpow : (1 / 2 : ℝ) ^ (p - 2) ≤ ((ξ - 1) / ξ) ^ (p - 2) :=
      Real.rpow_le_rpow (by positivity) hratio (by linarith)
    rw [Real.div_rpow (by positivity) zero_le_two, Real.one_rpow,
      Real.div_rpow hξ1.le hξ0.le, div_le_div_iff₀ (by positivity) (by positivity),
      one_mul] at hpow
    have hsplit : (2 : ℝ) ^ (p - 1) = 2 * (2 : ℝ) ^ (p - 2) := by
      conv_lhs => rw [show p - 1 = 1 + (p - 2) by ring]
      rw [Real.rpow_add zero_lt_two, Real.rpow_one]
    have h2p2 : (2 : ℝ) ^ (p - 2) ≤ (2 : ℝ) ^ (p - 1) - 1 := by linarith
    have hstep : ξ ^ (p - 2) ≤ ((2 : ℝ) ^ (p - 1) - 1) * (ξ - 1) ^ (p - 2) := by
      calc ξ ^ (p - 2) ≤ (ξ - 1) ^ (p - 2) * (2 : ℝ) ^ (p - 2) := hpow
        _ ≤ (ξ - 1) ^ (p - 2) * ((2 : ℝ) ^ (p - 1) - 1) :=
            mul_le_mul_of_nonneg_left h2p2 (by positivity)
        _ = ((2 : ℝ) ^ (p - 1) - 1) * (ξ - 1) ^ (p - 2) := by ring
    have hderiv_nonneg : 0 ≤ ((2 : ℝ) ^ (p - 1) - 1) * ((p - 1) * (ξ - 1) ^ (p - 2)) -
        (p - 1) * ξ ^ (p - 2) := by
      have : (p - 1) * ξ ^ (p - 2) ≤ (p - 1) * (((2 : ℝ) ^ (p - 1) - 1) * (ξ - 1) ^ (p - 2)) :=
        mul_le_mul_of_nonneg_left hstep (by linarith)
      linarith
    have hslope_nonneg : 0 ≤ (k c - k 2) / (c - 2) := by linarith
    rw [div_nonneg_iff] at hslope_nonneg
    rcases hslope_nonneg with ⟨hc2, _⟩ | ⟨_, _⟩
    · dsimp [k] at hc2 hk2; linarith
    · linarith

private lemma lindqvist_scalar_ge_of_ge_two {p t : ℝ} (hp : 2 ≤ p) (ht : 2 ≤ t) :
    t ^ p / ((2 : ℝ) ^ (p - 1) - 1) ≤ (t - 1) ^ p - 1 + p * t := by
  have hc_pos : 0 < (2 : ℝ) ^ (p - 1) - 1 := zero_lt_one.trans_le (one_le_two_rpow_sub_one hp)
  let h : ℝ → ℝ := fun u ↦ (u - 1) ^ p - 1 + p * u - u ^ p / ((2 : ℝ) ^ (p - 1) - 1)
  have hh2 : 0 ≤ h 2 := by
    dsimp [h]
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.one_rpow, sub_self, zero_add,
      sub_nonneg, div_le_iff₀ hc_pos]
    have hsplit : (2 : ℝ) ^ p = 2 * (2 : ℝ) ^ (p - 1) := by
      conv_lhs => rw [show p = 1 + (p - 1) by ring]
      rw [Real.rpow_add zero_lt_two, Real.rpow_one]
    linarith [two_rpow_le_mul_two_rpow_sub_one hp]
  rcases eq_or_lt_of_le ht with rfl | hgt
  · dsimp [h] at hh2; linarith
  · have hd (u : ℝ) (hu : 2 ≤ u) :
        HasDerivAt h (p * (u - 1) ^ (p - 1) + p - p * u ^ (p - 1) / ((2 : ℝ) ^ (p - 1) - 1)) u := by
      have hu1 : 0 < u - 1 := by linarith
      have hu0 : 0 < u := by linarith
      have hd1 : HasDerivAt (fun r : ℝ ↦ (r - 1) ^ p - 1) (p * (u - 1) ^ (p - 1)) u := by
        simpa using
          (((hasDerivAt_id u).sub_const 1).rpow_const (p := p) (Or.inl hu1.ne')).sub_const 1
      exact ((hd1.add ((hasDerivAt_id u).const_mul p |>.congr_deriv (by ring))).sub
        ((Real.hasDerivAt_rpow_const (p := p) (Or.inl hu0.ne')).div_const _))
    obtain ⟨c, ⟨hc2, _⟩, hc⟩ := exists_hasDerivAt_eq_slope h _ hgt
      (fun u hu ↦ (hd u hu.1).continuousAt.continuousWithinAt) fun u hu ↦ hd u hu.1.le
    have hderiv_nonneg :
        0 ≤ p * (c - 1) ^ (p - 1) + p - p * c ^ (p - 1) / ((2 : ℝ) ^ (p - 1) - 1) := by
      have hbound : c ^ (p - 1) / ((2 : ℝ) ^ (p - 1) - 1) ≤ (c - 1) ^ (p - 1) + 1 := by
        rw [div_le_iff₀ hc_pos, mul_comm]
        exact rpow_sub_one_le_mul_sub_add_one hp hc2.le
      have hm := mul_le_mul_of_nonneg_left hbound (show 0 ≤ p by linarith)
      rw [← mul_div_assoc] at hm
      linarith
    have hslope_nonneg : 0 ≤ (h t - h 2) / (t - 2) := by linarith
    rw [div_nonneg_iff] at hslope_nonneg
    rcases hslope_nonneg with ⟨ht2, _⟩ | ⟨_, _⟩
    · dsimp [h] at ht2 hh2; linarith
    · linarith

private lemma lindqvist_unit_ge {p s t : ℝ} (hp : 2 < p) (ht : 0 < t) (hs : |s| ≤ t) :
    1 + p * s + t ^ p / ((2 : ℝ) ^ (p - 1) - 1) ≤ (1 + 2 * s + t ^ 2) ^ (p / 2) := by
  have hc_pos : 0 < (2 : ℝ) ^ (p - 1) - 1 := zero_lt_one.trans_le (one_le_two_rpow_sub_one hp.le)
  have hs_bounds := abs_le.mp hs
  let g : ℝ → ℝ := fun u ↦ (1 + 2 * u + t ^ 2) ^ (p / 2) - 1 - p * u
  have hquad_nonneg (u : ℝ) (hu : -t ≤ u) : 0 ≤ 1 + 2 * u + t ^ 2 := by
    nlinarith [sq_nonneg (t - 1)]
  have hg_deriv (u : ℝ) :
      HasDerivAt g (p * ((1 + 2 * u + t ^ 2) ^ ((p - 2) / 2) - 1)) u := by
    have hd_quad : HasDerivAt (fun r : ℝ ↦ 1 + 2 * r + t ^ 2) 2 u := by
      simpa using (((hasDerivAt_id u).const_mul 2).const_add 1).add_const (t ^ 2)
    have hd_rpow := (Real.hasDerivAt_rpow_const (x := 1 + 2 * u + t ^ 2) (p := p / 2)
      (Or.inr (by linarith))).comp u hd_quad
    refine ((hd_rpow.sub_const 1).sub ((hasDerivAt_id u).const_mul p)).congr_deriv ?_
    rw [show p / 2 - 1 = (p - 2) / 2 by ring]; ring
  have hg_inc {u₁ u₂ : ℝ} (hu₁ : -t ^ 2 / 2 ≤ u₁) (hle : u₁ ≤ u₂) : g u₁ ≤ g u₂ := by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · obtain ⟨c, ⟨hc1, _⟩, hc⟩ := exists_hasDerivAt_eq_slope g _ hlt
        (fun r _ ↦ (hg_deriv r).continuousAt.continuousWithinAt) fun r _ ↦ hg_deriv r
      have hc_pow : 1 ≤ (1 + 2 * c + t ^ 2) ^ ((p - 2) / 2) :=
        Real.one_le_rpow (by linarith) (by linarith)
      have hderiv0 : 0 ≤ p * ((1 + 2 * c + t ^ 2) ^ ((p - 2) / 2) - 1) :=
        mul_nonneg (by linarith) (by linarith)
      have hslope : 0 ≤ (g u₂ - g u₁) / (u₂ - u₁) := by linarith
      rw [div_nonneg_iff] at hslope
      rcases hslope with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
  have hg_dec {u₁ u₂ : ℝ} (hlow : -t ≤ u₁) (hu₂ : u₂ ≤ -t ^ 2 / 2) (hle : u₁ ≤ u₂) :
      g u₂ ≤ g u₁ := by
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · obtain ⟨c, ⟨hc1, hc2⟩, hc⟩ := exists_hasDerivAt_eq_slope g _ hlt
        (fun r _ ↦ (hg_deriv r).continuousAt.continuousWithinAt) fun r _ ↦ hg_deriv r
      have hc_pow : (1 + 2 * c + t ^ 2) ^ ((p - 2) / 2) ≤ 1 :=
        Real.rpow_le_one (hquad_nonneg c (hlow.trans hc1.le)) (by linarith) (by linarith)
      have hderiv0 : p * ((1 + 2 * c + t ^ 2) ^ ((p - 2) / 2) - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      have hslope : (g u₂ - g u₁) / (u₂ - u₁) ≤ 0 := by linarith
      rw [div_nonpos_iff] at hslope
      rcases hslope with ⟨_, h⟩ | ⟨h, _⟩ <;> linarith
  suffices hg_bound : t ^ p / ((2 : ℝ) ^ (p - 1) - 1) ≤ g s by dsimp [g] at hg_bound; linarith
  rcases le_total t 2 with ht2 | ht2
  · have hg_val : g (-t ^ 2 / 2) = p * t ^ 2 / 2 := by
      dsimp [g]; rw [show 1 + 2 * (-t ^ 2 / 2) + t ^ 2 = 1 by ring, Real.one_rpow]; ring
    have hg_ge : p * t ^ 2 / 2 ≤ g s := by
      rw [← hg_val]
      rcases le_total s (-t ^ 2 / 2) with hs_le | hs_ge
      · exact hg_dec hs_bounds.1 le_rfl hs_le
      · exact hg_inc le_rfl hs_ge
    refine le_trans ?_ hg_ge
    rw [div_le_iff₀ hc_pos]
    have ht_pow : t ^ p = t ^ 2 * t ^ (p - 2) := by
      conv_lhs => rw [show p = 2 + (p - 2) by ring]
      rw [Real.rpow_add ht, Real.rpow_two]
    have ht_le2 : t ^ (p - 2) ≤ (2 : ℝ) ^ (p - 2) := Real.rpow_le_rpow ht.le ht2 (by linarith)
    have h2_ineq : (2 : ℝ) ^ (p - 2) ≤ p / 2 * ((2 : ℝ) ^ (p - 1) - 1) := by
      have hsplit : (2 : ℝ) ^ (p - 1) = 2 * (2 : ℝ) ^ (p - 2) := by
        conv_lhs => rw [show p - 1 = 1 + (p - 2) by ring]
        rw [Real.rpow_add zero_lt_two, Real.rpow_one]
      linarith [two_rpow_le_mul_two_rpow_sub_one hp.le]
    rw [ht_pow]
    calc t ^ 2 * t ^ (p - 2) ≤ t ^ 2 * (2 : ℝ) ^ (p - 2) :=
          mul_le_mul_of_nonneg_left ht_le2 (sq_nonneg t)
      _ ≤ t ^ 2 * (p / 2 * ((2 : ℝ) ^ (p - 1) - 1)) :=
          mul_le_mul_of_nonneg_left h2_ineq (sq_nonneg t)
      _ = p * t ^ 2 / 2 * ((2 : ℝ) ^ (p - 1) - 1) := by ring
  · have hg_ge : g (-t) ≤ g s := hg_inc (by nlinarith) hs_bounds.1
    have hg_neg_t : g (-t) = (t - 1) ^ p - 1 + p * t := by
      dsimp [g]
      rw [show 1 + 2 * (-t) + t ^ 2 = (t - 1) ^ 2 by ring, ← Real.rpow_two (t - 1),
        ← Real.rpow_mul (by linarith), show (2 : ℝ) * (p / 2) = p by ring]
      ring
    rw [hg_neg_t] at hg_ge
    exact (lindqvist_scalar_ge_of_ge_two hp.le ht2).trans hg_ge

/-- **Lindqvist superquadratic `p`-convexity inequality.** For `2 ≤ p` and vectors `a, b` in any
real inner product space `E`,
`‖a‖ ^ p + p * ‖a‖ ^ (p - 2) * ⟪a, b⟫_ℝ + ‖b‖ ^ p / (2 ^ (p - 1) - 1) ≤ ‖a + b‖ ^ p`. -/
theorem lindqvist_norm_add_rpow_ge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : ℝ} (hp : 2 ≤ p) (a b : E) :
    ‖a‖ ^ p + p * ‖a‖ ^ (p - 2) * ⟪a, b⟫_ℝ + ‖b‖ ^ p / ((2 : ℝ) ^ (p - 1) - 1) ≤
      ‖a + b‖ ^ p := by
  rcases eq_or_lt_of_le hp with rfl | hgt
  · rw [show (2 : ℝ) - 2 = 0 by norm_num, Real.rpow_zero, mul_one,
      show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, show (2 : ℝ) - 1 = 1 by norm_num, div_one,
      Real.rpow_two, Real.rpow_two, Real.rpow_two, norm_add_sq_real]
  · have hp0 : 0 < p := by linarith
    rcases eq_or_ne b 0 with rfl | hb
    · simp [Real.zero_rpow hp0.ne']
    rcases eq_or_ne a 0 with rfl | ha
    · simp only [norm_zero, Real.zero_rpow hp0.ne', inner_zero_left, mul_zero, zero_add]
      exact div_le_self (Real.rpow_nonneg (norm_nonneg b) p) (one_le_two_rpow_sub_one hgt.le)
    · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
      have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb
      set s : ℝ := ⟪a, b⟫_ℝ / ‖a‖ ^ 2
      set t : ℝ := ‖b‖ / ‖a‖
      have hs_abs : |s| ≤ t := by
        dsimp [s, t]
        rw [abs_div, abs_of_pos (sq_pos_of_pos ha_pos)]
        calc |⟪a, b⟫_ℝ| / ‖a‖ ^ 2 ≤ (‖a‖ * ‖b‖) / ‖a‖ ^ 2 :=
              div_le_div_of_nonneg_right (abs_real_inner_le_norm a b) (sq_nonneg ‖a‖)
          _ = ‖b‖ / ‖a‖ := by rw [sq]; field_simp
      have hscale := mul_le_mul_of_nonneg_left
        (lindqvist_unit_ge hgt (div_pos hb_pos ha_pos) hs_abs) (Real.rpow_nonneg ha_pos.le p)
      have hlhs : ‖a‖ ^ p * (1 + p * s + t ^ p / ((2 : ℝ) ^ (p - 1) - 1)) =
          ‖a‖ ^ p + p * ‖a‖ ^ (p - 2) * ⟪a, b⟫_ℝ + ‖b‖ ^ p / ((2 : ℝ) ^ (p - 1) - 1) := by
        have h1 : ‖a‖ ^ p * s = ‖a‖ ^ (p - 2) * ⟪a, b⟫_ℝ := by
          dsimp [s]
          conv_lhs => rw [show p = (p - 2) + 2 by ring]
          rw [Real.rpow_add ha_pos, Real.rpow_two]; field_simp
        have h2 : ‖a‖ ^ p * t ^ p = ‖b‖ ^ p := by
          dsimp [t]
          rw [← Real.mul_rpow ha_pos.le (div_nonneg hb_pos.le ha_pos.le),
            mul_div_cancel₀ _ ha_pos.ne']
        calc ‖a‖ ^ p * (1 + p * s + t ^ p / ((2 : ℝ) ^ (p - 1) - 1))
            = ‖a‖ ^ p + p * (‖a‖ ^ p * s) + (‖a‖ ^ p * t ^ p) / ((2 : ℝ) ^ (p - 1) - 1) := by ring
          _ = ‖a‖ ^ p + p * ‖a‖ ^ (p - 2) * ⟪a, b⟫_ℝ + ‖b‖ ^ p / ((2 : ℝ) ^ (p - 1) - 1) := by
              rw [h1, h2]; ring
      have hrhs : ‖a‖ ^ p * (1 + 2 * s + t ^ 2) ^ (p / 2) = ‖a + b‖ ^ p := by
        have hquad : ‖a‖ ^ 2 * (1 + 2 * s + t ^ 2) = ‖a + b‖ ^ 2 := by
          dsimp [s, t]; rw [norm_add_sq_real]; field_simp
        have hap : ‖a‖ ^ p = (‖a‖ ^ 2) ^ (p / 2) := by
          rw [← Real.rpow_two ‖a‖, ← Real.rpow_mul ha_pos.le,
            show (2 : ℝ) * (p / 2) = p by ring]
        have hnonneg_q : 0 ≤ 1 + 2 * s + t ^ 2 := by
          have := (abs_le.mp hs_abs).1; nlinarith [sq_nonneg (t - 1)]
        rw [hap, ← Real.mul_rpow (sq_nonneg ‖a‖) hnonneg_q, hquad,
          ← Real.rpow_two ‖a + b‖, ← Real.rpow_mul (norm_nonneg (a + b)),
          show (2 : ℝ) * (p / 2) = p by ring]
      rwa [hlhs, hrhs] at hscale

/-! ### Integration by Parts, Smooth `|ψ|^p` Chain Rule, and Distributional Divergence -/

/-- Derivative of `t ↦ |t| ^ p` on `ℝ` for `1 < p`: at every `t : ℝ`, its derivative equals
`p * |t| ^ (p - 2) * t` when `t ≠ 0` and `0` when `t = 0`. -/
@[expose] def absRpowDeriv (p t : ℝ) : ℝ :=
  if t = 0 then 0 else p * |t| ^ (p - 2) * t

/-- Unfolding identity for `absRpowDeriv`. -/
theorem absRpowDeriv_def (p t : ℝ) :
    absRpowDeriv p t = if t = 0 then 0 else p * |t| ^ (p - 2) * t := rfl

/-- Evaluation of `absRpowDeriv` at `0`. -/
@[simp, grind =] theorem absRpowDeriv_zero (p : ℝ) : absRpowDeriv p 0 = 0 := by
  simp [absRpowDeriv]

/-- For `2 ≤ p`, `absRpowDeriv p t = p * |t| ^ (p - 2) * t` for all `t : ℝ` unconditionally. -/
theorem absRpowDeriv_eq_of_two_le {p : ℝ} (_hp : 2 ≤ p) (t : ℝ) :
    absRpowDeriv p t = p * |t| ^ (p - 2) * t := by
  by_cases ht : t = 0 <;> simp [absRpowDeriv, ht]

/-- Norm (absolute value) of `absRpowDeriv p t` for `1 < p`. -/
@[simp, grind =] theorem abs_absRpowDeriv {p : ℝ} (hp : 1 < p) (t : ℝ) :
    |absRpowDeriv p t| = |p| * |t| ^ (p - 1) := by
  by_cases ht : t = 0
  · simp [absRpowDeriv, ht, Real.zero_rpow (sub_ne_zero.mpr hp.ne')]
  · have hpos : 0 < |t| := abs_pos.mpr ht
    rw [absRpowDeriv, ite_eq_right_iff.mpr (fun h ↦ absurd h ht), abs_mul, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos hpos _), mul_assoc, ← Real.rpow_add_one hpos.ne']
    congr 2; ring

/-- Product identity `absRpowDeriv p t * t = p * |t| ^ p` for `1 < p`. -/
theorem absRpowDeriv_mul_self {p : ℝ} (hp : 1 < p) (t : ℝ) :
    absRpowDeriv p t * t = p * |t| ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  by_cases ht : t = 0
  · simp [absRpowDeriv, ht, Real.zero_rpow hp0.ne']
  · have hpos : 0 < |t| := abs_pos.mpr ht
    rw [absRpowDeriv, ite_eq_right_iff.mpr (fun h ↦ absurd h ht), mul_assoc, ← sq, ← sq_abs,
      ← Real.rpow_two |t|, mul_assoc, ← Real.rpow_add hpos]
    congr 2; ring

/-- Continuity of `absRpowDeriv p` on `ℝ` when `1 < p`. -/
theorem continuous_absRpowDeriv {p : ℝ} (hp : 1 < p) : Continuous (absRpowDeriv p) := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    rw [ContinuousAt, absRpowDeriv_zero, tendsto_zero_iff_norm_tendsto_zero]
    have hcont : ContinuousAt (fun s : ℝ ↦ |p| * |s| ^ (p - 1)) 0 :=
      continuousAt_const.mul (continuousAt_id.abs.rpow_const (Or.inr (sub_pos.mpr hp).le))
    simpa [Real.norm_eq_abs, abs_absRpowDeriv hp, Real.zero_rpow (sub_ne_zero.mpr hp.ne')] using
      hcont.tendsto
  · have heq : absRpowDeriv p =ᶠ[𝓝 t] fun s ↦ p * |s| ^ (p - 2) * s := by
      filter_upwards [eventually_ne_nhds ht] with s hs
      simp [absRpowDeriv, hs]
    rw [continuousAt_congr heq]
    exact ((continuousAt_const.mul
      (continuousAt_id.abs.rpow_const (Or.inl (abs_ne_zero.mpr ht)))).mul continuousAt_id)

/-- For `1 < p`, `t ↦ |t| ^ p` has derivative `absRpowDeriv p t` at every `t : ℝ`. -/
theorem hasDerivAt_abs_rpow {p : ℝ} (hp : 1 < p) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ |s| ^ p) (absRpowDeriv p t) t := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hne (s : ℝ) (hs : s ≠ 0) : HasDerivAt (fun r : ℝ ↦ |r| ^ p) (absRpowDeriv p s) s := by
    have hs_sq : 0 < s ^ 2 := sq_pos_of_ne_zero hs
    have heq : (fun r : ℝ ↦ |r| ^ p) = fun r : ℝ ↦ (r ^ 2) ^ (p / 2) := by
      ext r
      rw [← sq_abs, ← Real.rpow_two |r|, ← Real.rpow_mul (abs_nonneg r),
        show (2 : ℝ) * (p / 2) = p by ring]
    rw [heq, absRpowDeriv, ite_eq_right_iff.mpr (fun h ↦ absurd h hs)]
    have hd1 : HasDerivAt (fun r : ℝ ↦ r ^ 2) (2 * s) s :=
      ((hasDerivAt_id s).pow 2).congr_deriv (by simp [mul_comm])
    refine (hd1.rpow_const (p := p / 2) (Or.inl hs_sq.ne')).congr_deriv ?_
    have hpow : (s ^ 2) ^ (p / 2 - 1) = |s| ^ (p - 2) := by
      rw [← sq_abs, ← Real.rpow_two |s|, ← Real.rpow_mul (abs_nonneg s)]
      congr 1; ring
    rw [hpow]; ring
  by_cases ht : t = 0
  · subst ht
    exact hasDerivAt_of_hasDerivAt_of_ne (f := fun s : ℝ ↦ |s| ^ p)
      (g := absRpowDeriv p) hne
      (continuousAt_id.abs.rpow_const (Or.inr hp0.le))
      (continuous_absRpowDeriv hp).continuousAt
  · exact hne t ht

/-- For `1 < p`, `t ↦ |t| ^ p` is `C¹` on all of `ℝ`. -/
theorem contDiff_abs_rpow {p : ℝ} (hp : 1 < p) :
    ContDiff ℝ 1 (fun s : ℝ ↦ |s| ^ p) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ (hasDerivAt_abs_rpow hp s).differentiableAt, ?_⟩
  have hderiv : deriv (fun s : ℝ ↦ |s| ^ p) = absRpowDeriv p :=
    funext fun s ↦ (hasDerivAt_abs_rpow hp s).deriv
  rw [hderiv]
  exact continuous_absRpowDeriv hp

/-- Chain rule for the gradient of `x ↦ |ψ x| ^ p` (`1 < p`) at a point where `ψ` has a gradient. -/
theorem hasGradientAt_abs_rpow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {p : ℝ} (hp : 1 < p) {ψ : E → ℝ} {g x : E} (hψ : HasGradientAt ψ g x) :
    HasGradientAt (fun y : E ↦ |ψ y| ^ p) (absRpowDeriv p (ψ x) • g) x :=
  (hasDerivAt_abs_rpow hp (ψ x)).comp_hasGradientAt hψ

/-- Pointwise gradient formula for `x ↦ |ψ x| ^ p` (`1 < p`) where `ψ` is differentiable. -/
theorem gradient_abs_rpow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {p : ℝ} (hp : 1 < p) {ψ : E → ℝ} {x : E} (hψ : DifferentiableAt ℝ ψ x) :
    ∇ (fun y : E ↦ |ψ y| ^ p) x = absRpowDeriv p (ψ x) • ∇ ψ x :=
  (hasGradientAt_abs_rpow hp hψ.hasGradientAt).gradient

/-- Extending a `C¹` function on an open set `Ω` multiplied by a `C¹` weight `ψ` on `Ω` whose
topological support is compact and contained in `Ω` yields a globally `C¹` compactly supported
function on `E`. -/
theorem contDiff_smul_of_tsupport_subset {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {ψ : E → ℝ} {V : E → F}
    (hψ : ContDiffOn ℝ 1 ψ Ω) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω)
    (hV : ContDiffOn ℝ 1 V Ω) :
    ContDiff ℝ 1 (fun x ↦ ψ x • V x) ∧ HasCompactSupport (fun x ↦ ψ x • V x) := by
  have hsupp : HasCompactSupport (fun x ↦ ψ x • V x) := by
    refine hψc.mono fun x hx ↦ ?_
    rw [Function.mem_support] at hx ⊢
    intro h0; apply hx; simp [h0]
  refine ⟨contDiff_iff_contDiffAt.mpr fun x ↦ ?_, hsupp⟩
  by_cases hx : x ∈ (Ω : Set E)
  · exact (hψ.contDiffAt (Ω.isOpen.mem_nhds hx)).smul (hV.contDiffAt (Ω.isOpen.mem_nhds hx))
  · have hnot : x ∉ tsupport ψ := fun hmem ↦ hx (hψΩ hmem)
    have hzero : (fun y ↦ ψ y • V y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with y hy
      simp [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport ψ from hy)]
    exact contDiffAt_const.congr_of_eventuallyEq hzero

/-- **Integration by parts on an open domain.** If `F : E → E` and `ψ : E → ℝ` are `C¹` on an open
set `Ω`, and `ψ` has compact support contained in `Ω`, then
`∫ x in Ω, ψ x * tr(DF(x)) = -∫ x in Ω, ⟪∇ ψ x, F x⟫_ℝ`. -/
theorem setIntegral_mul_trace_fderiv_eq_neg_setIntegral_inner_gradient
    {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]
    {Ω : Opens E} {ψ : E → ℝ} {F : E → E}
    (hψ : ContDiffOn ℝ 1 ψ Ω) (hψc : HasCompactSupport ψ) (hψΩ : tsupport ψ ⊆ Ω)
    (hF : ContDiffOn ℝ 1 F Ω) :
    ∫ x in (Ω : Set E), ψ x * LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E) ∂μ =
      -∫ x in (Ω : Set E), ⟪∇ ψ x, F x⟫_ℝ ∂μ := by
  classical
  let W : E → E := fun x ↦ if x ∈ (Ω : Set E) then ψ x • F x else 0
  have hW_eq (x : E) : W x = ψ x • F x := by
    dsimp [W]
    split_ifs with hx
    · rfl
    · have h0 : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hψΩ hmem)
      rw [h0, zero_smul]
  have hW_reg := contDiff_smul_of_tsupport_subset hψ hψc hψΩ hF
  have hW_diff : ContDiff ℝ 1 W := by simpa [funext hW_eq] using hW_reg.1
  have hW_supp : HasCompactSupport W := by simpa [funext hW_eq] using hW_reg.2
  have hzero := TauCeti.integral_trace_fderiv_eq_zero (mu := μ) hW_diff hW_supp
  let g₁ : E → ℝ := fun x ↦
    if x ∈ (Ω : Set E) then ψ x * LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E) else 0
  let g₂ : E → ℝ := fun x ↦ if x ∈ (Ω : Set E) then ⟪∇ ψ x, F x⟫_ℝ else 0
  have hpt (x : E) : LinearMap.trace ℝ E (fderiv ℝ W x : E →ₗ[ℝ] E) = g₁ x + g₂ x := by
    by_cases hx : x ∈ (Ω : Set E)
    · have hdψ : DifferentiableAt ℝ ψ x :=
        (hψ.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
      have hdF : DifferentiableAt ℝ F x :=
        (hF.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt one_ne_zero
      have hWeq : W =ᶠ[𝓝 x] fun y ↦ ψ y • F y := Eventually.of_forall hW_eq
      rw [hWeq.fderiv_eq, TauCeti.trace_fderiv_smul hdψ hdF]
      dsimp [g₁, g₂]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hx h, ite_eq_left_iff.mpr fun h ↦ absurd hx h,
        inner_gradient_left]
    · have hnot : x ∉ tsupport ψ := fun hmem ↦ hx (hψΩ hmem)
      have hW0 : W =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with y hy
        rw [hW_eq, image_eq_zero_of_notMem_tsupport (show y ∉ tsupport ψ from hy), zero_smul,
          Pi.zero_apply]
      rw [hW0.fderiv_eq, fderiv_zero]; dsimp [g₁, g₂]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx, ite_eq_right_iff.mpr fun h ↦ absurd h hx]
      simp
  have hg₁_reg : ContDiff ℝ 0 g₁ ∧ HasCompactSupport g₁ := by
    have hg₁_supp : HasCompactSupport g₁ :=
      hψc.mono fun x hx ↦ by
        rw [Function.mem_support] at hx ⊢
        intro h0; apply hx
        dsimp [g₁]; split_ifs <;> simp [h0]
    refine ⟨contDiff_zero.mpr (continuous_iff_continuousAt.mpr fun x ↦ ?_), hg₁_supp⟩
    by_cases hx : x ∈ (Ω : Set E)
    · have hcψ : ContinuousAt ψ x := (hψ.contDiffAt (Ω.isOpen.mem_nhds hx)).continuousAt
      have hcF : ContinuousAt (fun y ↦ LinearMap.trace ℝ E (fderiv ℝ F y : E →ₗ[ℝ] E)) x := by
        have hdf : ContinuousAt (fderiv ℝ F) x :=
          (hF.contDiffAt (Ω.isOpen.mem_nhds hx)).continuousAt_fderiv one_ne_zero
        have hcomp := (TauCeti.traceCLM ℝ E).continuous.continuousAt.comp hdf
        simpa only [Function.comp_def, TauCeti.traceCLM_apply] using hcomp
      have heq : g₁ =ᶠ[𝓝 x] fun y ↦ ψ y * LinearMap.trace ℝ E (fderiv ℝ F y : E →ₗ[ℝ] E) := by
        filter_upwards [Ω.isOpen.mem_nhds hx] with y hy
        exact ite_eq_left_iff.mpr fun h ↦ absurd hy h
      exact (hcψ.mul hcF).congr heq.symm
    · have hnot : x ∉ tsupport ψ := fun hmem ↦ hx (hψΩ hmem)
      have heq : g₁ =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with y hy
        dsimp [g₁]; split_ifs <;>
          simp [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport ψ from hy)]
      exact continuousAt_const.congr heq.symm
  have hg₂_reg : Continuous g₂ ∧ HasCompactSupport g₂ := by
    have hgrad_supp : HasCompactSupport (∇ ψ) := hψc.gradient
    have hg₂_supp : HasCompactSupport g₂ :=
      hgrad_supp.mono fun x hx ↦ by
        rw [Function.mem_support] at hx ⊢
        intro h0; apply hx
        dsimp [g₂]; split_ifs <;> simp [h0]
    refine ⟨continuous_iff_continuousAt.mpr fun x ↦ ?_, hg₂_supp⟩
    by_cases hx : x ∈ (Ω : Set E)
    · have hcg : ContinuousAt (∇ ψ) x :=
        ((hψ.contDiffAt (Ω.isOpen.mem_nhds hx)).gradient_right (m := 0) (by simp)).continuousAt
      have hcF : ContinuousAt F x := (hF.contDiffAt (Ω.isOpen.mem_nhds hx)).continuousAt
      have heq : g₂ =ᶠ[𝓝 x] fun y ↦ ⟪∇ ψ y, F y⟫_ℝ := by
        filter_upwards [Ω.isOpen.mem_nhds hx] with y hy
        exact ite_eq_left_iff.mpr fun h ↦ absurd hy h
      exact (hcg.inner hcF).congr heq.symm
    · have hnot : x ∉ tsupport ψ := fun hmem ↦ hx (hψΩ hmem)
      have heq : g₂ =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hnot] with y hy
        have hy' : y ∉ tsupport ψ := hy
        dsimp [g₂]; split_ifs <;> simp [TauCeti.gradient_of_notMem_tsupport hy']
      exact continuousAt_const.congr heq.symm
  have hint₁ : Integrable g₁ μ :=
    (contDiff_zero.mp hg₁_reg.1).integrable_of_hasCompactSupport hg₁_reg.2
  have hint₂ : Integrable g₂ μ :=
    hg₂_reg.1.integrable_of_hasCompactSupport hg₂_reg.2
  simp_rw [hpt] at hzero
  rw [integral_add hint₁ hint₂] at hzero
  have hset₁ : ∫ x, g₁ x ∂μ =
      ∫ x in (Ω : Set E), ψ x * LinearMap.trace ℝ E (fderiv ℝ F x : E →ₗ[ℝ] E) ∂μ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set E))
      fun x hx ↦ by dsimp [g₁]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx]
    exact setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ by
      dsimp [g₁]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx h
  have hset₂ : ∫ x, g₂ x ∂μ = ∫ x in (Ω : Set E), ⟪∇ ψ x, F x⟫_ℝ ∂μ := by
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set E))
      fun x hx ↦ by dsimp [g₂]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx]
    exact setIntegral_congr_fun Ω.isOpen.measurableSet fun x hx ↦ by
      dsimp [g₂]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx h
  linarith

/-- Coordinate formula for the divergence `tr(DF(x))` on `EuclideanSpace ℝ (Fin n)`. -/
theorem trace_fderiv_euclidean_eq_sum {n : ℕ} (F : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
        (fderiv ℝ F x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      ∑ i : Fin n, (fderiv ℝ F x (EuclideanSpace.single i 1)) i := by
  have h := LinearMap.trace_eq_sum_inner
    (fderiv ℝ F x : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))
    (EuclideanSpace.basisFun (Fin n) ℝ)
  rw [h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.basisFun_apply]
  simp [EuclideanSpace.inner_single_left]

/-- A vector field `V : E → E` on an open set `Ω` has nonpositive distributional divergence
(`-div V ≥ 0` in the sense of distributions on `Ω`) if `0 ≤ ∫ x in Ω, ⟪V x, ∇ η x⟫_ℝ` for every
nonnegative smooth compactly supported test function `η ∈ 𝓓(Ω, ℝ)`. -/
@[expose] def HasNonnegNegDistributionalDiv {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasureSpace E] (Ω : Opens E) (V : E → E) : Prop :=
  ∀ η : 𝓓(Ω, ℝ), (∀ x, 0 ≤ η x) → 0 ≤ ∫ x in (Ω : Set E), ⟪V x, ∇ (η : E → ℝ) x⟫_ℝ

/-- Unfolding identity for `HasNonnegNegDistributionalDiv`. -/
theorem hasNonnegNegDistributionalDiv_def {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasureSpace E] (Ω : Opens E) (V : E → E) :
    HasNonnegNegDistributionalDiv Ω V ↔
      ∀ η : 𝓓(Ω, ℝ), (∀ x, 0 ≤ η x) → 0 ≤ ∫ x in (Ω : Set E), ⟪V x, ∇ (η : E → ℝ) x⟫_ℝ :=
  Iff.rfl

/-- Classical `C¹` vector fields on `Ω` with pointwise nonpositive divergence `tr(DV) ≤ 0` satisfy
`HasNonnegNegDistributionalDiv Ω V`. -/
theorem hasNonnegNegDistributionalDiv_of_trace_fderiv_nonpos
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    {Ω : Opens E} {V : E → E} (hV : ContDiffOn ℝ 1 V Ω)
    (hdiv : ∀ x ∈ Ω, LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) ≤ 0) :
    HasNonnegNegDistributionalDiv Ω V := fun η hη ↦ by
  have hibp := setIntegral_mul_trace_fderiv_eq_neg_setIntegral_inner_gradient (μ := volume)
    (η.contDiff.of_le (by simp)).contDiffOn η.hasCompactSupport η.tsupport_subset hV
  have hcomm : ∫ x in (Ω : Set E), ⟪V x, ∇ (η : E → ℝ) x⟫_ℝ =
      ∫ x in (Ω : Set E), ⟪∇ (η : E → ℝ) x, V x⟫_ℝ :=
    setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ real_inner_comm _ _
  rw [hcomm]
  have hnonpos : ∫ x in (Ω : Set E),
      (η : E → ℝ) x * LinearMap.trace ℝ E (fderiv ℝ V x : E →ₗ[ℝ] E) ≤ 0 := by
    rw [← neg_nonneg, ← integral_neg]
    refine setIntegral_nonneg Ω.isOpen.measurableSet fun x hx ↦ ?_
    exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (hη x) (hdiv x hx))
  linarith

/-- Extending `HasNonnegNegDistributionalDiv Ω V` by mollification from smooth test functions
`𝓓(Ω, ℝ)` to any nonnegative `C¹` function `f` with compact support contained in `Ω`, when `V` is
continuous on `Ω`. -/
theorem HasNonnegNegDistributionalDiv.setIntegral_inner_gradient_nonneg_of_contDiff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    {Ω : Opens E} {V : E → E} (hV_dist : HasNonnegNegDistributionalDiv Ω V)
    (hV_cont : ContinuousOn V Ω) {f : E → ℝ} (hf_diff : ContDiff ℝ 1 f)
    (hf_supp : HasCompactSupport f) (hf_Ω : tsupport f ⊆ Ω) (hf_nonneg : ∀ x, 0 ≤ f x) :
    0 ≤ ∫ x in (Ω : Set E), ⟪V x, ∇ f x⟫_ℝ := by
  by_contra hlt
  push Not at hlt
  set I := ∫ x in (Ω : Set E), ⟪V x, ∇ f x⟫_ℝ
  have hneg : 0 < -I := neg_pos.mpr hlt
  obtain ⟨δ, hδ_pos, hcthick⟩ := hf_supp.exists_cthickening_subset_open Ω.isOpen hf_Ω
  set K := cthickening δ (tsupport f)
  have hK_compact : IsCompact K := hf_supp.cthickening
  have hsub_K : tsupport f ⊆ K := self_subset_cthickening _
  obtain ⟨M, hM⟩ := hK_compact.bddAbove_image (continuous_norm.comp_continuousOn
    (hV_cont.mono hcthick))
  set C : ℝ := max M 0 + 1
  have hC_pos : 0 < C := by dsimp [C]; positivity
  have hV_bound : ∀ x ∈ K, ‖V x‖ ≤ C := fun x hx ↦ by
    have := hM (mem_image_of_mem (fun y ↦ ‖V y‖) hx); dsimp [C]; linarith [le_max_left M 0]
  have hvol_fin : volume K < ⊤ := hK_compact.measure_lt_top
  set A : ℝ := (volume K).toReal + 1
  have hA_pos : 0 < A := by dsimp [A]; positivity
  set ε : ℝ := (-I) / (2 * C * A)
  have hε_pos : 0 < ε := div_pos hneg (by positivity)
  have hDf_cont : Continuous (fderiv ℝ f) := hf_diff.continuous_fderiv one_ne_zero
  obtain ⟨η₂, hη₂, hDf_uc⟩ := Metric.uniformContinuous_iff.mp
    ((hf_supp.fderiv ℝ).uniformContinuous_of_continuous hDf_cont) ε hε_pos
  set r := min η₂ δ
  have hr_pos : 0 < r := lt_min hη₂ hδ_pos
  let ρ : ContDiffBump (0 : E) := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
  set g : E → ℝ := ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f
  have hgs : tsupport g ⊆ K := by
    have hsupp : Function.support g ⊆ thickening ρ.rOut (tsupport f) :=
      (support_convolution_subset _).trans <| by
        rw [ρ.support_normed_eq, ← ball_add_zero]; exact add_subset_add_left (subset_tsupport f)
    exact (closure_mono hsupp).trans <| (closure_thickening_subset_cthickening _ _).trans <|
      cthickening_mono (min_le_right _ _) _
  let η : 𝓓(Ω, ℝ) :=
    ⟨g, ρ.hasCompactSupport_normed.contDiff_convolution_left _ ρ.contDiff_normed
      hf_diff.continuous.locallyIntegrable,
      hK_compact.of_isClosed_subset (isClosed_tsupport g) hgs, hgs.trans hcthick⟩
  have hη_nonneg (x : E) : 0 ≤ η x := integral_nonneg fun t ↦ mul_nonneg (ρ.nonneg_normed _)
    (hf_nonneg _)
  have hη_grad_dist (x : E) : ‖∇ (η : E → ℝ) x - ∇ f x‖ ≤ ε := by
    rw [TauCeti.norm_gradient_sub_gradient_eq_norm_fderiv_sub, ← dist_eq_norm]
    have hD : fderiv ℝ (η : E → ℝ) x =
        (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] fderiv ℝ f) x := by
      change fderiv ℝ g x = _
      rw [(hf_supp.hasFDerivAt_convolution_right _ ρ.continuous_normed.locallyIntegrable
        hf_diff x).fderiv, convolution_def, convolution_def]
      exact congrArg _ (funext fun t ↦ ContinuousLinearMap.ext fun v ↦ by simp)
    rw [hD]
    exact ρ.dist_normed_convolution_le hDf_cont.aestronglyMeasurable fun y hy ↦
      (hDf_uc ((mem_ball.mp hy).trans_le (min_le_left _ _))).le
  have h0_le : 0 ≤ ∫ x in (Ω : Set E), ⟪V x, ∇ (η : E → ℝ) x⟫_ℝ := hV_dist η hη_nonneg
  have hset_eq_K (h : E → ℝ) (hh : ∀ x ∉ K, h x = 0) :
      ∫ x in (Ω : Set E), h x = ∫ x in K, h x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ hh x fun hxK ↦
      hx (hcthick hxK)).trans (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      hh x hx).symm
  have hη_int_K : ∫ x in (Ω : Set E), ⟪V x, ∇ (η : E → ℝ) x⟫_ℝ =
      ∫ x in K, ⟪V x, ∇ (η : E → ℝ) x⟫_ℝ :=
    hset_eq_K _ fun x hx ↦ by
      have : x ∉ tsupport (η : E → ℝ) := fun hmem ↦ hx (hgs hmem)
      rw [TauCeti.gradient_of_notMem_tsupport this, inner_zero_right]
  have hf_int_K : I = ∫ x in K, ⟪V x, ∇ f x⟫_ℝ :=
    hset_eq_K _ fun x hx ↦ by
      have : x ∉ tsupport f := fun hmem ↦ hx (hsub_K hmem)
      rw [TauCeti.gradient_of_notMem_tsupport this, inner_zero_right]
  have hint_η : IntegrableOn (fun x ↦ ⟪V x, ∇ (η : E → ℝ) x⟫_ℝ) K volume :=
    ((hV_cont.mono hcthick).inner
      (η.contDiff.continuous_gradient (by simp)).continuousOn).integrableOn_compact hK_compact
  have hint_f : IntegrableOn (fun x ↦ ⟪V x, ∇ f x⟫_ℝ) K volume :=
    ((hV_cont.mono hcthick).inner
      (hf_diff.continuous_gradient one_ne_zero).continuousOn).integrableOn_compact hK_compact
  have hdiff_le : (∫ x in K, ⟪V x, ∇ (η : E → ℝ) x⟫_ℝ) - (∫ x in K, ⟪V x, ∇ f x⟫_ℝ) ≤
      (C * ε) * (volume K).toReal := by
    rw [← integral_sub hint_η hint_f]
    calc ∫ x in K, (⟪V x, ∇ (η : E → ℝ) x⟫_ℝ - ⟪V x, ∇ f x⟫_ℝ)
        ≤ ‖∫ x in K, (⟪V x, ∇ (η : E → ℝ) x⟫_ℝ - ⟪V x, ∇ f x⟫_ℝ)‖ := Real.le_norm_self _
      _ ≤ (C * ε) * volume.real K := by
          refine norm_setIntegral_le_of_norm_le_const hvol_fin fun x hx ↦ ?_
          rw [← inner_sub_right]
          calc ‖⟪V x, ∇ (η : E → ℝ) x - ∇ f x⟫_ℝ‖
              ≤ ‖V x‖ * ‖∇ (η : E → ℝ) x - ∇ f x‖ := norm_inner_le_norm _ _
            _ ≤ C * ε := mul_le_mul (hV_bound x hx) (hη_grad_dist x) (norm_nonneg _) hC_pos.le
      _ = (C * ε) * (volume K).toReal := by rfl
  have hsmall : (C * ε) * (volume K).toReal < -I := by
    have hvol_le : (volume K).toReal < A := by dsimp [A]; linarith
    calc (C * ε) * (volume K).toReal
        ≤ (C * ε) * A := mul_le_mul_of_nonneg_left hvol_le.le (by positivity)
      _ = (-I) / 2 := by dsimp [ε]; field_simp
      _ < -I := by linarith
  rw [hη_int_K] at h0_le
  rw [← hf_int_K] at hdiff_le
  linarith

/-! ### Maz'ya's Inequality on `EuclideanSpace ℝ (Fin n)` -/

private def mazyaRegField {n : ℕ} (hn : 2 ≤ n) (ε : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  let y := x ⟨n - 2, by omega⟩
  let z := x ⟨n - 1, by omega⟩
  let s := y ^ 2 + z ^ 2 + ε ^ 2
  (y * z ^ 2 * s ^ (-3 / 2 : ℝ)) • EuclideanSpace.single ⟨n - 2, by omega⟩ 1 +
    (z * (y ^ 2 + 2 * z ^ 2 + 2 * ε ^ 2) * s ^ (-3 / 2 : ℝ)) •
      EuclideanSpace.single ⟨n - 1, by omega⟩ 1

private lemma contDiff_mazyaRegField {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (_hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (mazyaRegField hn ε) := by
  let py := (EuclideanSpace.proj (𝕜 := ℝ) (⟨n - 2, by omega⟩ : Fin n)).contDiff (n := (⊤ : ℕ∞))
  let pz := (EuclideanSpace.proj (𝕜 := ℝ) (⟨n - 1, by omega⟩ : Fin n)).contDiff (n := (⊤ : ℕ∞))
  have hs : ContDiff ℝ (⊤ : ℕ∞)
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        (x ⟨n - 2, by omega⟩ ^ 2 + x ⟨n - 1, by omega⟩ ^ 2 + ε ^ 2) ^ (-3 / 2 : ℝ)) :=
    ((py.pow 2).add (pz.pow 2) |>.add contDiff_const).rpow_const_of_ne fun x ↦ by dsimp; positivity
  unfold mazyaRegField
  exact ((py.mul (pz.pow 2) |>.mul hs).smul contDiff_const).add
    ((pz.mul ((py.pow 2).add (contDiff_const.mul (pz.pow 2)) |>.add contDiff_const) |>.mul hs).smul
      contDiff_const)

private lemma norm_mazyaRegField_le {n : ℕ} (hn : 2 ≤ n) {p ε : ℝ} (hp : 1 < p) (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖mazyaRegField hn ε x‖ ≤
      2 * |x ⟨n - 1, by omega⟩| ^ ((p - 1) / p) /
        (lastTwoSqSum hn x + ε ^ 2) ^ ((p - 1) / (2 * p)) := by
  let i₁ : Fin n := ⟨n - 2, by omega⟩
  let i₂ : Fin n := ⟨n - 1, by omega⟩
  have hne : i₁ ≠ i₂ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [i₁, i₂] at hv; omega
  set y := x i₁
  set z := x i₂
  set s := y ^ 2 + z ^ 2 + ε ^ 2
  have hs_pos : 0 < s := by dsimp [s]; positivity
  have hs_eq : lastTwoSqSum hn x + ε ^ 2 = s := by simp [s, y, z, i₁, i₂]
  rw [hs_eq]
  set c₁ := y * z ^ 2 * s ^ (-3 / 2 : ℝ)
  set c₂ := z * (y ^ 2 + 2 * z ^ 2 + 2 * ε ^ 2) * s ^ (-3 / 2 : ℝ)
  have horth : ⟪c₁ • EuclideanSpace.single i₁ (1 : ℝ),
      c₂ • EuclideanSpace.single i₂ (1 : ℝ)⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_smul_right, EuclideanSpace.inner_single_right]
    simp [hne]
  have hnorm_sq : ‖mazyaRegField hn ε x‖ ^ 2 = c₁ ^ 2 + c₂ ^ 2 := by
    change ‖c₁ • EuclideanSpace.single i₁ (1 : ℝ) + c₂ • EuclideanSpace.single i₂ (1 : ℝ)‖ ^ 2 = _
    rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul, norm_smul,
      PiLp.norm_single, PiLp.norm_single, norm_one, mul_one, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  have hs_pow3 : (s ^ (-3 / 2 : ℝ)) ^ 2 = s ^ (-3 : ℝ) := by
    rw [← Real.rpow_two, ← Real.rpow_mul hs_pos.le]; congr 1; norm_num
  have hpoly : (y * z ^ 2) ^ 2 + (z * (y ^ 2 + 2 * z ^ 2 + 2 * ε ^ 2)) ^ 2 ≤
      4 * z ^ 2 * s ^ 2 := by
    dsimp [s]
    have : 0 ≤ z ^ 2 * (3 * y ^ 4 + 3 * y ^ 2 * z ^ 2 + 4 * y ^ 2 * ε ^ 2) :=
      mul_nonneg (sq_nonneg z) (by positivity)
    linarith
  have hc_sq : c₁ ^ 2 + c₂ ^ 2 ≤ 4 * z ^ 2 / s := by
    have hfactor : c₁ ^ 2 + c₂ ^ 2 =
        ((y * z ^ 2) ^ 2 + (z * (y ^ 2 + 2 * z ^ 2 + 2 * ε ^ 2)) ^ 2) * s ^ (-3 : ℝ) := by
      dsimp [c₁, c₂]
      rw [mul_pow, mul_pow, mul_pow, mul_pow, hs_pow3]
      ring
    rw [hfactor]
    calc ((y * z ^ 2) ^ 2 + (z * (y ^ 2 + 2 * z ^ 2 + 2 * ε ^ 2)) ^ 2) * s ^ (-3 : ℝ)
        ≤ (4 * z ^ 2 * s ^ 2) * s ^ (-3 : ℝ) :=
          mul_le_mul_of_nonneg_right hpoly (by positivity)
      _ = 4 * z ^ 2 * (s ^ 2 * s ^ (-3 : ℝ)) := by ring
      _ = 4 * z ^ 2 / s := by
          rw [← Real.rpow_two s, ← Real.rpow_add hs_pos, show (2 : ℝ) + (-3) = -1 by norm_num,
            Real.rpow_neg_one, div_eq_mul_inv]
  have hnorm_le1 : ‖mazyaRegField hn ε x‖ ≤ 2 * |z| / s ^ (1 / 2 : ℝ) := by
    have hrhs_nonneg : 0 ≤ 2 * |z| / s ^ (1 / 2 : ℝ) := by positivity
    rw [← sq_le_sq₀ (norm_nonneg _) hrhs_nonneg, hnorm_sq, div_pow,
      ← Real.rpow_two (s ^ (1 / 2 : ℝ)), ← Real.rpow_mul hs_pos.le,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, Real.rpow_one]
    have h4 : (2 * |z|) ^ 2 / s = 4 * z ^ 2 / s := by rw [mul_pow, sq_abs]; norm_num
    rw [h4]
    exact hc_sq
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hz_le : |z| ≤ s ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by dsimp [s]; linarith [sq_nonneg y, sq_nonneg ε])
  refine hnorm_le1.trans ?_
  by_cases hz0 : z = 0
  · simp [hz0, Real.zero_rpow (div_ne_zero (sub_ne_zero.mpr hp.ne') hp0.ne')]
  · have hz_pos : 0 < |z| := abs_pos.mpr hz0
    have hz_split : |z| = |z| ^ ((p - 1) / p) * |z| ^ (1 / p) := by
      rw [← Real.rpow_add hz_pos, show (p - 1) / p + 1 / p = 1 by field_simp; ring,
        Real.rpow_one]
    have hz_pow_le : |z| ^ (1 / p) ≤ (s ^ (1 / 2 : ℝ)) ^ (1 / p) :=
      Real.rpow_le_rpow hz_pos.le hz_le (by positivity)
    rw [← Real.rpow_mul hs_pos.le, show (1 / 2 : ℝ) * (1 / p) = 1 / (2 * p) by ring] at hz_pow_le
    calc 2 * |z| / s ^ (1 / 2 : ℝ)
        = 2 * |z| ^ ((p - 1) / p) * (|z| ^ (1 / p) * s ^ (-1 / 2 : ℝ)) := by
          conv_lhs => rw [hz_split]
          rw [div_eq_mul_inv, show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.rpow_neg hs_pos.le]
          ring
      _ ≤ 2 * |z| ^ ((p - 1) / p) * (s ^ (1 / (2 * p)) * s ^ (-1 / 2 : ℝ)) := by gcongr
      _ = 2 * |z| ^ ((p - 1) / p) / s ^ ((p - 1) / (2 * p)) := by
          rw [← Real.rpow_add hs_pos,
            show 1 / (2 * p) + (-1 / 2 : ℝ) = -((p - 1) / (2 * p)) by field_simp; ring,
            Real.rpow_neg hs_pos.le, ← div_eq_mul_inv]

private lemma trace_fderiv_mazyaRegField_ge {n : ℕ} (hn : 2 ≤ n) {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin n)) :
    (lastTwoSqSum hn x + ε ^ 2) ^ (-1 / 2 : ℝ) ≤
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
        (fderiv ℝ (mazyaRegField hn ε) x :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) := by
  let i₁ : Fin n := ⟨n - 2, by omega⟩
  let i₂ : Fin n := ⟨n - 1, by omega⟩
  have hne : i₁ ≠ i₂ := fun h ↦ by have hv := congrArg Fin.val h; dsimp [i₁, i₂] at hv; omega
  set y := x i₁
  set z := x i₂
  set s := y ^ 2 + z ^ 2 + ε ^ 2
  have hs_pos : 0 < s := by dsimp [s]; positivity
  let ψ₁ : EuclideanSpace ℝ (Fin n) → ℝ :=
    ((fun w : EuclideanSpace ℝ (Fin n) ↦ w i₁) * fun w ↦ w i₂ ^ 2) *
      fun w ↦ (w i₁ ^ 2 + w i₂ ^ 2 + ε ^ 2) ^ (-3 / 2 : ℝ)
  let ψ₂ : EuclideanSpace ℝ (Fin n) → ℝ :=
    (fun w : EuclideanSpace ℝ (Fin n) ↦ w i₂) *
      (((fun w : EuclideanSpace ℝ (Fin n) ↦ w i₁ ^ 2) +
        fun w ↦ 2 * w i₂ ^ 2) + fun _ ↦ 2 * ε ^ 2) *
      fun w ↦ (w i₁ ^ 2 + w i₂ ^ 2 + ε ^ 2) ^ (-3 / 2 : ℝ)
  have hpy : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ w i₁)
      (EuclideanSpace.proj (𝕜 := ℝ) i₁) x := (EuclideanSpace.proj (𝕜 := ℝ) i₁).hasFDerivAt
  have hpz : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ w i₂)
      (EuclideanSpace.proj (𝕜 := ℝ) i₂) x := (EuclideanSpace.proj (𝕜 := ℝ) i₂).hasFDerivAt
  have hds : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ w i₁ ^ 2 + w i₂ ^ 2 + ε ^ 2)
      ((2 * y) • EuclideanSpace.proj (𝕜 := ℝ) i₁ + (2 * z) • EuclideanSpace.proj (𝕜 := ℝ) i₂) x :=
    (((hpy.pow 2).add (hpz.pow 2)).add_const (ε ^ 2)).congr_fderiv (by ext v; simp [y, z])
  have hds_pow : HasFDerivAt
      (fun w : EuclideanSpace ℝ (Fin n) ↦ (w i₁ ^ 2 + w i₂ ^ 2 + ε ^ 2) ^ (-3 / 2 : ℝ))
      ((-3 / 2 * s ^ (-5 / 2 : ℝ)) • ((2 * y) • EuclideanSpace.proj (𝕜 := ℝ) i₁ +
        (2 * z) • EuclideanSpace.proj (𝕜 := ℝ) i₂)) x := by
    refine (hds.rpow_const (p := -3 / 2) (Or.inl hs_pos.ne')).congr_fderiv ?_
    ext v; change (-3 / 2 : ℝ) * s ^ (-3 / 2 - 1 : ℝ) * (2 * y * v i₁ + 2 * z * v i₂) =
      (-3 / 2 * s ^ (-5 / 2 : ℝ)) * (2 * y * v i₁ + 2 * z * v i₂)
    rw [show (-3 / 2 - 1 : ℝ) = -5 / 2 by norm_num]
  have hdφ₁ := (hpy.mul (hpz.pow 2)).mul hds_pow
  have hd_quad₂ := ((hpy.pow 2).add ((hpz.pow 2).const_mul 2)).add_const (2 * ε ^ 2)
  have hdφ₂ := (hpz.mul hd_quad₂).mul hds_pow
  have hdW₁ := hdφ₁.differentiableAt.smul
    (differentiableAt_const (EuclideanSpace.single i₁ (1 : ℝ)))
  have hdW₂ := hdφ₂.differentiableAt.smul
    (differentiableAt_const (EuclideanSpace.single i₂ (1 : ℝ)))
  have hW_eq : mazyaRegField hn ε =
      (fun w ↦ ψ₁ w • EuclideanSpace.single i₁ (1 : ℝ)) +
        (fun w ↦ ψ₂ w • EuclideanSpace.single i₂ (1 : ℝ)) := by
    ext w j; simp [mazyaRegField, ψ₁, ψ₂, i₁, i₂]
  have hfd_add : fderiv ℝ (mazyaRegField hn ε) x =
      fderiv ℝ (fun w ↦ ψ₁ w • EuclideanSpace.single i₁ (1 : ℝ)) x +
        fderiv ℝ (fun w ↦ ψ₂ w • EuclideanSpace.single i₂ (1 : ℝ)) x := by
    rw [hW_eq]; exact fderiv_add hdW₁ hdW₂
  have htr₁ : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      (fderiv ℝ (fun w ↦ ψ₁ w • EuclideanSpace.single i₁ (1 : ℝ)) x :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      (fderiv ℝ ψ₁ x) (EuclideanSpace.single i₁ (1 : ℝ)) :=
    TauCeti.trace_fderiv_smul_const hdφ₁.differentiableAt _
  have htr₂ : LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
      (fderiv ℝ (fun w ↦ ψ₂ w • EuclideanSpace.single i₂ (1 : ℝ)) x :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      (fderiv ℝ ψ₂ x) (EuclideanSpace.single i₂ (1 : ℝ)) :=
    TauCeti.trace_fderiv_smul_const hdφ₂.differentiableAt _
  have hf2 : fderiv ℝ ψ₂ x = _ := hdφ₂.fderiv
  rw [hfd_add, ContinuousLinearMap.toLinearMap_add, map_add, htr₁, htr₂, hdφ₁.fderiv, hf2]
  have hp11 : EuclideanSpace.proj (𝕜 := ℝ) i₁ (EuclideanSpace.single i₁ (1 : ℝ)) = 1 := by simp
  have hp12 : EuclideanSpace.proj (𝕜 := ℝ) i₁ (EuclideanSpace.single i₂ (1 : ℝ)) = 0 := by
    simp [hne.symm]
  have hp21 : EuclideanSpace.proj (𝕜 := ℝ) i₂ (EuclideanSpace.single i₁ (1 : ℝ)) = 0 := by
    simp [hne]
  have hp22 : EuclideanSpace.proj (𝕜 := ℝ) i₂ (EuclideanSpace.single i₂ (1 : ℝ)) = 1 := by simp
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hp11, hp12, hp21, hp22,
    Pi.add_apply, Pi.mul_apply]
  have hs_split1 : s ^ (-3 / 2 : ℝ) = s * s ^ (-5 / 2 : ℝ) := by
    conv_lhs => rw [show (-3 / 2 : ℝ) = 1 + (-5 / 2) by norm_num]
    rw [Real.rpow_add hs_pos, Real.rpow_one]
  have hs_split2 : s ^ (-1 / 2 : ℝ) = s ^ 2 * s ^ (-5 / 2 : ℝ) := by
    conv_lhs => rw [show (-1 / 2 : ℝ) = 2 + (-5 / 2) by norm_num]
    rw [Real.rpow_add hs_pos, Real.rpow_two]
  have hs_eq : lastTwoSqSum hn x + ε ^ 2 = s := by simp [s, y, z, i₁, i₂]
  rw [hs_eq]
  have halg : z ^ 2 * s + y * z ^ 2 * (-3 / 2 * (2 * y)) +
      (y ^ 2 + 2 * z ^ 2 + 2 * ε ^ 2 + z * (4 * z)) * s +
      z * (y ^ 2 + 2 * z ^ 2 + 2 * ε ^ 2) * (-3 / 2 * (2 * z)) =
      s * (y ^ 2 + z ^ 2 + 2 * ε ^ 2) := by dsimp [s]; ring
  have htrace_eq :
      (y * z ^ 2 * (-3 / 2 * s ^ (-5 / 2 : ℝ) * (2 * y * 1 + 2 * z * 0)) +
          s ^ (-3 / 2 : ℝ) * (y * (2 • z ^ (2 - 1) * 0) + z ^ 2 * 1)) +
        (z * (y ^ 2 + 2 * z ^ 2 + 2 * ε ^ 2) *
            (-3 / 2 * s ^ (-5 / 2 : ℝ) * (2 * y * 0 + 2 * z * 1)) +
          s ^ (-3 / 2 : ℝ) *
            (z * (2 • y ^ (2 - 1) * 0 + 2 * (2 • z ^ (2 - 1) * 1)) +
              (y ^ 2 + 2 * z ^ 2 + 2 * ε ^ 2) * 1)) =
      s * (y ^ 2 + z ^ 2 + 2 * ε ^ 2) * s ^ (-5 / 2 : ℝ) := by
    rw [hs_split1, show (2 - 1 : ℕ) = 1 by rfl, pow_one, nsmul_eq_mul, nsmul_eq_mul]
    linear_combination s ^ (-5 / 2 : ℝ) * halg
  change s ^ (-1 / 2 : ℝ) ≤
    (y * z ^ 2 * (-3 / 2 * s ^ (-5 / 2 : ℝ) * (2 * y * 1 + 2 * z * 0)) +
        s ^ (-3 / 2 : ℝ) * (y * (2 • z ^ (2 - 1) * 0) + z ^ 2 * 1)) +
      (z * (y ^ 2 + 2 * z ^ 2 + 2 * ε ^ 2) *
          (-3 / 2 * s ^ (-5 / 2 : ℝ) * (2 * y * 0 + 2 * z * 1)) +
        s ^ (-3 / 2 : ℝ) *
          (z * (2 • y ^ (2 - 1) * 0 + 2 * (2 • z ^ (2 - 1) * 1)) +
            (y ^ 2 + 2 * z ^ 2 + 2 * ε ^ 2) * 1))
  rw [htrace_eq, hs_split2]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  have : s ≤ y ^ 2 + z ^ 2 + 2 * ε ^ 2 := by dsimp [s]; linarith [sq_nonneg ε]
  nlinarith

private lemma mazya_regularized_inequality {n : ℕ} (hn : 2 ≤ n) {p ε : ℝ} (hp : 1 < p)
    (hε : 0 < ε) {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_diff : ContDiff ℝ 1 φ)
    (hφ_supp : HasCompactSupport φ) :
    ∫ x : EuclideanSpace ℝ (Fin n),
        |φ x| ^ p * (lastTwoSqSum hn x + ε ^ 2) ^ (-1 / 2 : ℝ) ≤
      (2 * p) ^ p * ∫ x : EuclideanSpace ℝ (Fin n),
        |x ⟨n - 1, by omega⟩| ^ (p - 1) * ‖∇ φ x‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let ψ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ |φ x| ^ p
  have hψ_diff : ContDiff ℝ 1 ψ := (contDiff_abs_rpow hp).comp hφ_diff
  have hψ_supp : HasCompactSupport ψ :=
    hφ_supp.mono fun x hx ↦ by
      rw [Function.mem_support] at hx ⊢
      intro h0; apply hx; simp [ψ, h0, Real.zero_rpow hp0.ne']
  have hW_diff : ContDiff ℝ 1 (mazyaRegField hn ε) := (contDiff_mazyaRegField hn hε).of_le (by simp)
  have hibp := setIntegral_mul_trace_fderiv_eq_neg_setIntegral_inner_gradient
    (Ω := (⊤ : Opens (EuclideanSpace ℝ (Fin n)))) (μ := volume)
    hψ_diff.contDiffOn hψ_supp (by simp) hW_diff.contDiffOn
  simp only [Opens.coe_top, Measure.restrict_univ] at hibp
  have hw_cont : Continuous (fun x ↦ (lastTwoSqSum hn x + ε ^ 2) ^ (-1 / 2 : ℝ)) :=
    ((contDiff_lastTwoSqSum hn).continuous.add continuous_const).rpow_const fun x ↦ by
      change (lastTwoSqSum hn x + ε ^ 2) ≠ 0 ∨ _
      exact Or.inl (by linarith [lastTwoSqSum_nonneg hn x, sq_pos_of_pos hε])
  have hint_lhs : Integrable (fun x ↦ ψ x * (lastTwoSqSum hn x + ε ^ 2) ^ (-1 / 2 : ℝ)) :=
    (hψ_diff.continuous.mul hw_cont).integrable_of_hasCompactSupport hψ_supp.mul_right
  have hint_tr : Integrable (fun x ↦ ψ x *
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (fderiv ℝ (mazyaRegField hn ε) x :
        EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) := by
    have htr_cont : Continuous (fun x ↦ LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
        (fderiv ℝ (mazyaRegField hn ε) x :
          EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))) := by
      have hcomp := (TauCeti.traceCLM ℝ (EuclideanSpace ℝ (Fin n))).continuous.comp
        (hW_diff.continuous_fderiv one_ne_zero)
      simpa only [Function.comp_def, TauCeti.traceCLM_apply] using hcomp
    exact (hψ_diff.continuous.mul htr_cont).integrable_of_hasCompactSupport hψ_supp.mul_right
  set I := ∫ x, ψ x * (lastTwoSqSum hn x + ε ^ 2) ^ (-1 / 2 : ℝ)
  have hI_nonneg : 0 ≤ I := integral_nonneg fun x ↦
    mul_nonneg (by dsimp [ψ]; positivity)
      (Real.rpow_nonneg (by linarith [lastTwoSqSum_nonneg hn x, sq_nonneg ε]) _)
  have hstep1 : I ≤ -∫ x, ⟪∇ ψ x, mazyaRegField hn ε x⟫_ℝ := by
    rw [← hibp]
    exact integral_mono hint_lhs hint_tr fun x ↦
      mul_le_mul_of_nonneg_left (trace_fderiv_mazyaRegField_ge hn hε x) (by dsimp [ψ]; positivity)
  let f₁ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ (ψ x * (lastTwoSqSum hn x + ε ^ 2) ^ (-1 / 2 : ℝ)) ^ ((p - 1) / p)
  let f₂ : EuclideanSpace ℝ (Fin n) → ℝ :=
    fun x ↦ |x ⟨n - 1, by omega⟩| ^ ((p - 1) / p) * ‖∇ φ x‖
  have hf₁_cont : Continuous f₁ :=
    (hψ_diff.continuous.mul hw_cont).rpow_const fun _ ↦ Or.inr (by positivity)
  have hf₂_cont : Continuous f₂ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) ⟨n - 1, by omega⟩).continuous.abs.rpow_const
      fun _ ↦ Or.inr (by positivity)).mul (hφ_diff.continuous_gradient one_ne_zero).norm
  have hf₁_supp : HasCompactSupport f₁ :=
    hψ_supp.mono fun x hx ↦ by
      rw [Function.mem_support] at hx ⊢
      intro h0; apply hx
      simp [f₁, h0, Real.zero_rpow (div_ne_zero (sub_ne_zero.mpr hp.ne') hp0.ne')]
  have hf₂_supp : HasCompactSupport f₂ :=
    hφ_supp.gradient.mono fun x hx ↦ by
      rw [Function.mem_support] at hx ⊢; intro h0; apply hx; simp [f₂, h0]
  have hint_inner : Integrable (fun x ↦ -⟪∇ ψ x, mazyaRegField hn ε x⟫_ℝ) :=
    ((hψ_diff.continuous_gradient one_ne_zero).inner hW_diff.continuous).neg
      |>.integrable_of_hasCompactSupport
        (hψ_supp.gradient.mono fun x hx ↦ by
          rw [Function.mem_support] at hx ⊢; intro h0; apply hx; simp [h0])
  have hint_prod : Integrable (fun x ↦ (2 * p) * (f₁ x * f₂ x)) :=
    (continuous_const.mul (hf₁_cont.mul hf₂_cont)).integrable_of_hasCompactSupport
      (hf₂_supp.mono fun x hx ↦ by
        rw [Function.mem_support] at hx ⊢; intro h0; apply hx; simp [h0])
  have hstep2 : -∫ x, ⟪∇ ψ x, mazyaRegField hn ε x⟫_ℝ ≤ (2 * p) * ∫ x, f₁ x * f₂ x := by
    rw [← integral_neg, ← integral_const_mul]
    refine integral_mono hint_inner hint_prod fun x ↦ ?_
    have hdφ : DifferentiableAt ℝ φ x := hφ_diff.differentiable one_ne_zero x
    have hgradψ : ∇ ψ x = absRpowDeriv p (φ x) • ∇ φ x := gradient_abs_rpow hp hdφ
    have hnorm_gradψ : ‖∇ ψ x‖ = p * |φ x| ^ (p - 1) * ‖∇ φ x‖ := by
      rw [hgradψ, norm_smul, Real.norm_eq_abs, abs_absRpowDeriv hp, abs_of_pos hp0]
    have hs_pos : 0 < lastTwoSqSum hn x + ε ^ 2 := by
      linarith [lastTwoSqSum_nonneg hn x, sq_pos_of_pos hε]
    have hf₁_eq : f₁ x = |φ x| ^ (p - 1) / (lastTwoSqSum hn x + ε ^ 2) ^ ((p - 1) / (2 * p)) := by
      dsimp [f₁, ψ]
      change (|φ x| ^ p * (lastTwoSqSum hn x + ε ^ 2) ^ (-1 / 2 : ℝ)) ^ ((p - 1) / p) = _
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hs_pos.le _),
        ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hp0.ne',
        ← Real.rpow_mul hs_pos.le,
        show (-1 / 2 : ℝ) * ((p - 1) / p) = -((p - 1) / (2 * p)) by ring,
        Real.rpow_neg hs_pos.le, ← div_eq_mul_inv]
      simp [lastTwoSqSum_apply]
    calc -⟪∇ ψ x, mazyaRegField hn ε x⟫_ℝ
        ≤ ‖⟪∇ ψ x, mazyaRegField hn ε x⟫_ℝ‖ := neg_le_abs _
      _ ≤ ‖∇ ψ x‖ * ‖mazyaRegField hn ε x‖ := norm_inner_le_norm _ _
      _ ≤ (p * |φ x| ^ (p - 1) * ‖∇ φ x‖) *
            (2 * |x ⟨n - 1, by omega⟩| ^ ((p - 1) / p) /
              (lastTwoSqSum hn x + ε ^ 2) ^ ((p - 1) / (2 * p))) := by
          rw [hnorm_gradψ]
          exact mul_le_mul_of_nonneg_left (norm_mazyaRegField_le hn hp hε x) (by positivity)
      _ = (2 * p) * (f₁ x * f₂ x) := by rw [hf₁_eq]; dsimp [f₂]; ring
  set r := p / (p - 1)
  have hconj : r.HolderConjugate p := by
    rw [Real.holderConjugate_iff]
    exact ⟨by dsimp [r]; rw [lt_div_iff₀ (by linarith)]; linarith, by dsimp [r]; field_simp; ring⟩
  have hf₁_r : (fun x ↦ f₁ x ^ r) = fun x ↦ ψ x * (lastTwoSqSum hn x + ε ^ 2) ^ (-1 / 2 : ℝ) := by
    ext x
    have hnn : 0 ≤ lastTwoSqSum hn x + ε ^ 2 := by
      linarith [lastTwoSqSum_nonneg hn x, sq_nonneg ε]
    change ((ψ x * (lastTwoSqSum hn x + ε ^ 2) ^ (-1 / 2 : ℝ)) ^ ((p - 1) / p)) ^ (p / (p - 1)) = _
    rw [← Real.rpow_mul (mul_nonneg (by dsimp [ψ]; positivity) (Real.rpow_nonneg hnn _)),
      show (p - 1) / p * (p / (p - 1)) = 1 by field_simp, Real.rpow_one]
  have hf₂_p : (fun x ↦ f₂ x ^ p) =
      fun x ↦ |x ⟨n - 1, by omega⟩| ^ (p - 1) * ‖∇ φ x‖ ^ p := by
    ext x; dsimp [f₂]
    rw [Real.mul_rpow (by positivity) (norm_nonneg _), ← Real.rpow_mul (abs_nonneg _),
      div_mul_cancel₀ _ hp0.ne']
  set G := ∫ x, |x ⟨n - 1, by omega⟩| ^ (p - 1) * ‖∇ φ x‖ ^ p
  have hG_nonneg : 0 ≤ G := integral_nonneg fun x ↦ by positivity
  have hint_G : Integrable (fun x ↦ |x ⟨n - 1, by omega⟩| ^ (p - 1) * ‖∇ φ x‖ ^ p) := by
    rw [← hf₂_p]
    exact (hf₂_cont.rpow_const fun _ ↦ Or.inr hp0.le).integrable_of_hasCompactSupport
      (hf₂_supp.mono fun x hx ↦ by
        rw [Function.mem_support] at hx ⊢; intro h0; apply hx; simp [h0, Real.zero_rpow hp0.ne'])
  have hmem₁ : MemLp f₁ (ENNReal.ofReal r) volume := hf₁_cont.memLp_of_hasCompactSupport hf₁_supp
  have hmem₂ : MemLp f₂ (ENNReal.ofReal p) volume := hf₂_cont.memLp_of_hasCompactSupport hf₂_supp
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
    (Eventually.of_forall fun x ↦ Real.rpow_nonneg
      (mul_nonneg (by dsimp [ψ]; positivity) (Real.rpow_nonneg
        (by linarith [lastTwoSqSum_nonneg hn x, sq_nonneg ε]) _)) _)
    (Eventually.of_forall fun x ↦ by dsimp [f₂]; positivity) hmem₁ hmem₂
  rw [hf₁_r, hf₂_p] at hholder
  rw [show (1 / r : ℝ) = (p - 1) / p by dsimp [r]; field_simp] at hholder
  have hcomb : I ≤ (2 * p) * (I ^ ((p - 1) / p) * G ^ (1 / p)) :=
    hstep1.trans (hstep2.trans (mul_le_mul_of_nonneg_left hholder (by positivity)))
  rcases eq_or_lt_of_le hI_nonneg with hI0 | hI_pos
  · rw [← hI0]; positivity
  · have hcancel : I / I ^ ((p - 1) / p) = I ^ (1 / p) := by
      have hexp_ne : 1 - (p - 1) / p ≠ 0 := by
        have : 1 - (p - 1) / p = 1 / p := by field_simp; ring
        rw [this]; positivity
      rw [← Real.rpow_one_sub' hI_pos.le hexp_ne]; congr 1; field_simp; ring
    have hstep3 : I ^ (1 / p) ≤ (2 * p) * G ^ (1 / p) := by
      rw [← hcancel, div_le_iff₀ (by positivity)]; linarith
    have hstep4 := Real.rpow_le_rpow (by positivity) hstep3 hp0.le
    rwa [← Real.rpow_mul hI_nonneg, one_div_mul_cancel hp0.ne', Real.rpow_one,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hG_nonneg,
      one_div_mul_cancel hp0.ne', Real.rpow_one] at hstep4

private lemma ae_lastTwoSqSum_pos {n : ℕ} (hn : 2 ≤ n) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n), 0 < lastTwoSqSum hn x := by
  let i₂ : Fin n := ⟨n - 1, by omega⟩
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ := EuclideanSpace.projₗ i₂
  have hker_ne_top : LinearMap.ker L ≠ ⊤ := fun htop ↦ by
    have hmem : EuclideanSpace.single i₂ (1 : ℝ) ∈ LinearMap.ker L := by rw [htop]; trivial
    rw [LinearMap.mem_ker] at hmem; simp [L] at hmem
  have hnull : volume (LinearMap.ker L : Set (EuclideanSpace ℝ (Fin n))) = 0 :=
    MeasureTheory.Measure.addHaar_submodule volume (LinearMap.ker L) hker_ne_top
  filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
  have hzne : x i₂ ≠ 0 := by simpa [L] using hx
  rw [lastTwoSqSum_apply]
  linarith [sq_pos_of_ne_zero hzne, sq_nonneg (x ⟨n - 2, by omega⟩)]

private lemma lintegral_abs_rpow_div_sqrt_lastTwoSqSum_le {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (hp : 1 < p) {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_diff : ContDiff ℝ 1 φ)
    (hφ_supp : HasCompactSupport φ) :
    ∫⁻ x : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (|φ x| ^ p / Real.sqrt (lastTwoSqSum hn x)) ≤
      ENNReal.ofReal ((2 * p) ^ p *
        ∫ x : EuclideanSpace ℝ (Fin n), |x ⟨n - 1, by omega⟩| ^ (p - 1) * ‖∇ φ x‖ ^ p) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let εseq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 1)⁻¹
  have hεpos (k : ℕ) : 0 < εseq k := by dsimp [εseq]; positivity
  have hεlim : Tendsto εseq atTop (𝓝 0) := by
    simpa [εseq] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  let F : ℕ → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun k x ↦ ENNReal.ofReal (|φ x| ^ p * (lastTwoSqSum hn x + εseq k ^ 2) ^ (-1 / 2 : ℝ))
  have hF_meas (k : ℕ) : AEMeasurable (F k) volume := by
    refine Measurable.aemeasurable (ENNReal.measurable_ofReal.comp ?_)
    exact (hφ_diff.continuous.abs.rpow_const fun _ ↦ Or.inr hp0.le).measurable.mul
      (((contDiff_lastTwoSqSum hn).continuous.add continuous_const).rpow_const fun x ↦ by
        change (lastTwoSqSum hn x + εseq k ^ 2) ≠ 0 ∨ _
        exact Or.inl (by linarith [lastTwoSqSum_nonneg hn x, sq_pos_of_pos (hεpos k)])).measurable
  have hae_lim : ∀ᵐ x : EuclideanSpace ℝ (Fin n),
      ENNReal.ofReal (|φ x| ^ p / Real.sqrt (lastTwoSqSum hn x)) ≤
        liminf (fun k ↦ F k x) atTop := by
    filter_upwards [ae_lastTwoSqSum_pos hn] with x hx_pos
    have htend : Tendsto (fun k ↦ F k x) atTop
        (𝓝 (ENNReal.ofReal (|φ x| ^ p / Real.sqrt (lastTwoSqSum hn x)))) := by
      have h1 : Tendsto
          (fun k ↦ |φ x| ^ p * (lastTwoSqSum hn x + εseq k ^ 2) ^ (-1 / 2 : ℝ)) atTop
          (𝓝 (|φ x| ^ p * (lastTwoSqSum hn x + 0 ^ 2) ^ (-1 / 2 : ℝ))) :=
        tendsto_const_nhds.mul ((tendsto_const_nhds.add (hεlim.pow 2)).rpow_const
          (Or.inl (by linarith [sq_nonneg (0 : ℝ)])))
      have hval : |φ x| ^ p * (lastTwoSqSum hn x + 0 ^ 2) ^ (-1 / 2 : ℝ) =
          |φ x| ^ p / Real.sqrt (lastTwoSqSum hn x) := by
        rw [zero_pow two_ne_zero, add_zero, show (-1 / 2 : ℝ) = -(1 / 2) by ring,
          Real.rpow_neg hx_pos.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
      rw [hval] at h1
      exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp h1
    exact htend.liminf_eq.ge
  calc ∫⁻ x, ENNReal.ofReal (|φ x| ^ p / Real.sqrt (lastTwoSqSum hn x))
      ≤ ∫⁻ x, liminf (fun k ↦ F k x) atTop := lintegral_mono_ae hae_lim
    _ ≤ liminf (fun k ↦ ∫⁻ x, F k x) atTop := lintegral_liminf_le' hF_meas
    _ ≤ ENNReal.ofReal ((2 * p) ^ p *
          ∫ x, |x ⟨n - 1, by omega⟩| ^ (p - 1) * ‖∇ φ x‖ ^ p) := by
        refine liminf_le_of_frequently_le' (Frequently.of_forall fun k ↦ ?_)
        have hk_int : Integrable
            (fun x ↦ |φ x| ^ p * (lastTwoSqSum hn x + εseq k ^ 2) ^ (-1 / 2 : ℝ)) := by
          refine Continuous.integrable_of_hasCompactSupport ?_
            (hφ_supp.mono fun x hx ↦ by
              rw [Function.mem_support] at hx ⊢
              intro h0; apply hx; simp [h0, Real.zero_rpow hp0.ne'])
          exact (hφ_diff.continuous.abs.rpow_const fun _ ↦ Or.inr hp0.le).mul
            (((contDiff_lastTwoSqSum hn).continuous.add continuous_const).rpow_const fun x ↦ by
              change (lastTwoSqSum hn x + εseq k ^ 2) ≠ 0 ∨ _
              exact Or.inl (by linarith [lastTwoSqSum_nonneg hn x, sq_pos_of_pos (hεpos k)]))
        rw [← ofReal_integral_eq_lintegral_ofReal hk_int (Eventually.of_forall fun x ↦ by
          exact mul_nonneg (by positivity)
            (Real.rpow_nonneg (by linarith [lastTwoSqSum_nonneg hn x, sq_nonneg (εseq k)]) _))]
        exact ENNReal.ofReal_le_ofReal (mazya_regularized_inequality hn hp (hεpos k) hφ_diff
          hφ_supp)

/-- Integrability of the singular Maz'ya integrand `|φ x| ^ p / √(x_{n-1}^2 + x_n^2)` for any
compactly supported `C¹` function `φ` on `EuclideanSpace ℝ (Fin n)` (`2 ≤ n`, `1 < p`). -/
theorem integrable_abs_rpow_div_sqrt_lastTwoSqSum {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p)
    {φ : EuclideanSpace ℝ (Fin n) → ℝ} (hφ_diff : ContDiff ℝ 1 φ)
    (hφ_supp : HasCompactSupport φ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      |φ x| ^ p / Real.sqrt (lastTwoSqSum hn x)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hmeas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) ↦ |φ x| ^ p / Real.sqrt (lastTwoSqSum hn x)) volume :=
    ((hφ_diff.continuous.abs.rpow_const fun _ ↦ Or.inr hp0.le).measurable.div
      ((contDiff_lastTwoSqSum hn).continuous.measurable.sqrt)).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  have hle := lintegral_abs_rpow_div_sqrt_lastTwoSqSum_le hn hp hφ_diff hφ_supp
  have heq : ∫⁻ x, ‖|φ x| ^ p / Real.sqrt (lastTwoSqSum hn x)‖ₑ =
      ∫⁻ x, ENNReal.ofReal (|φ x| ^ p / Real.sqrt (lastTwoSqSum hn x)) :=
    lintegral_congr fun x ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
  rw [hasFiniteIntegral_iff_eNorm, heq]
  exact hle.trans_lt ENNReal.ofReal_lt_top

/-- **Maz'ya's inequality (`1 < p`, `2 ≤ n`).** For any compactly supported `C¹` function
`φ : EuclideanSpace ℝ (Fin n) → ℝ`,
`(1 / (2 * p) ^ p) * ∫ |φ x| ^ p / √(x_{n-1}^2 + x_n^2) ≤ ∫ |x_n| ^ (p - 1) * ‖∇ φ x‖ ^ p`. -/
theorem mazya_inequality {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p)
    (φ : EuclideanSpace ℝ (Fin n) → ℝ) (hφ_diff : ContDiff ℝ 1 φ)
    (hφ_supp : HasCompactSupport φ) :
    (1 / (2 * p) ^ p) *
        ∫ x : EuclideanSpace ℝ (Fin n), |φ x| ^ p / Real.sqrt (lastTwoSqSum hn x) ≤
      ∫ x : EuclideanSpace ℝ (Fin n), |x ⟨n - 1, by omega⟩| ^ (p - 1) * ‖∇ φ x‖ ^ p := by
  have hint := integrable_abs_rpow_div_sqrt_lastTwoSqSum hn hp hφ_diff hφ_supp
  have hlint := lintegral_abs_rpow_div_sqrt_lastTwoSqSum_le hn hp hφ_diff hφ_supp
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun x ↦ by positivity)] at hlint
  have hG_nonneg : 0 ≤ (2 * p) ^ p *
      ∫ x : EuclideanSpace ℝ (Fin n), |x ⟨n - 1, by omega⟩| ^ (p - 1) * ‖∇ φ x‖ ^ p :=
    mul_nonneg (by positivity) (integral_nonneg fun x ↦ by positivity)
  rw [one_div_mul_eq_div, div_le_iff₀' (by positivity)]
  exact (ENNReal.ofReal_le_ofReal_iff hG_nonneg).mp hlint

/-- **Maz'ya's inequality on open domains for test functions `φ ∈ 𝓓(Ω, ℝ)`.** -/
theorem mazya_inequality_testFunction {n : ℕ} (hn : 2 ≤ n) {p : ℝ} (hp : 1 < p)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))} (φ : 𝓓(Ω, ℝ)) :
    (1 / (2 * p) ^ p) *
        ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          |φ x| ^ p / Real.sqrt (lastTwoSqSum hn x) ≤
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        |x ⟨n - 1, by omega⟩| ^ (p - 1) * ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hlhs : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        |φ x| ^ p / Real.sqrt (lastTwoSqSum hn x) =
      ∫ x : EuclideanSpace ℝ (Fin n), |φ x| ^ p / Real.sqrt (lastTwoSqSum hn x) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      simp [image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (φ.tsupport_subset hmem),
        Real.zero_rpow hp0.ne']
  have hrhs : ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
        |x ⟨n - 1, by omega⟩| ^ (p - 1) * ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p =
      ∫ x : EuclideanSpace ℝ (Fin n),
        |x ⟨n - 1, by omega⟩| ^ (p - 1) * ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖ ^ p :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      have hnot : x ∉ tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ) :=
        fun hmem ↦ hx (φ.tsupport_subset hmem)
      simp [TauCeti.gradient_of_notMem_tsupport hnot, Real.zero_rpow hp0.ne']
  rw [hlhs, hrhs]
  exact mazya_inequality hn hp φ (φ.contDiff.of_le (by simp)) φ.hasCompactSupport

end Papers.arxiv_2108_04522
