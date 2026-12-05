module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heng Yang, Ling Liang, Luca Carlone,
   Kim-Chuan Toh, "An inexact projected gradient method with rounding and lifting by nonlinear
   programming for solving rank-one semidefinite relaxation of polynomial optimization",
   arXiv:2105.14033, https://arxiv.org/abs/2105.14033, DOI:
   https://doi.org/10.1007/s10107-022-01912-6. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2105_14033.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order

/-!
# Inexact Projected Gradient Method (iPGM) for Standard-Form SDPs

This module formalizes the inexact projected gradient method (iPGM) for standard-form semidefinite
programs over `Matrix.SymmFrobenius n` and `ProperCone.psdCone n` from Yang, Liang, Carlone, and
Toh (*STRIDE*, `arXiv:2105.14033`), together with its global non-asymptotic convergence analysis:

1. **Inexact projected gradient step and sequence predicates**: `IsIpgmStep` capturing cone
   membership, primal residual tolerance, dual stationarity, and complementary slackness; its
   Moreau projection characterization `isIpgmStep_iff_eq_proj`; the full sequence predicate
   `IsIpgmSeq`; and the tail-shift constructors `isIpgmSeq_shift_of_steps` and `IsIpgmSeq.shift`.
2. **Fundamental one-step inequality**: `ipgm_step_inner_cost_ge` bounding the objective difference
   against any positive-semidefinite test matrix.
3. **Global convergence bounds**: the descent and optimality specializations `ipgm_descent_step` and
   `ipgm_opt_step`, weighted telescoping `ipgm_weighted_telescoping_step`, summed bound
   `ipgm_summed_weighted_bound`, upper and lower objective-gap bounds `ipgm_inner_cost_sub_le` and
   `ipgm_neg_norm_mul_le_inner_cost_sub`, `O(1 / k)` primal feasibility and objective-value
   convergence (`ipgm_primal_residual_le`, `ipgm_abs_inner_cost_sub_le`, `ipgm_tendsto_inner_cost`),
   explicit and `O(1 / √(k σ_k))` dual-feasibility bounds
   (`ipgm_dual_residual_explicit_bound_of_two_le`, `ipgm_dual_residual_O_inv_sqrt_mul`), and the
   combined theorem `thm_iPGM`.
4. **Step-size rate corollaries**: `O(1 / k)` combined convergence for linear step sizes
   `σ_k ≥ c k` (`thm_iPGM_linear_stepsize_O_inv_k`); `O(1 / k)` primal/objective and `O(k^{-3/4})`
   dual rates for `σ_k ≥ c √k` (`thm_iPGM_sqrt_stepsize_rates`); `O(1 / k)` combined convergence
   for `σ_k ≥ c √k` under exact projections via `∑_{j=1}^k σ_j` weighting
   (`thm_iPGM_sqrt_stepsize_exact_O_inv_k`); and the rate sharpness check
   `not_O_inv_k_of_inv_sqrt_mul_sqrt`.
5. **Non-vacuity witness**: an active `Fin 2` trace-constrained SDP instance (`finTwo_ipgm_witness`)
   starting from a suboptimal primal-feasible matrix with strictly increasing step sizes and
   strictly positive inexactness tolerances.

All proofs use only standard Lean axioms.

## Main declarations

- `Papers.arxiv_2105_14033.IsIpgmStep`, `Papers.arxiv_2105_14033.isIpgmStep_def`,
  `Papers.arxiv_2105_14033.isIpgmStep_iff`, `Papers.arxiv_2105_14033.isIpgmStep_iff_eq_proj`.
- `Papers.arxiv_2105_14033.IsIpgmSeq`, `Papers.arxiv_2105_14033.isIpgmSeq_def`,
  `Papers.arxiv_2105_14033.isIpgmSeq_iff`, `Papers.arxiv_2105_14033.isIpgmSeq_shift_of_steps`,
  `Papers.arxiv_2105_14033.IsIpgmSeq.shift`.
- `Papers.arxiv_2105_14033.ipgm_step_inner_cost_ge`,
  `Papers.arxiv_2105_14033.ipgm_descent_step`, `Papers.arxiv_2105_14033.ipgm_opt_step`,
  `Papers.arxiv_2105_14033.ipgm_weighted_telescoping_step`,
  `Papers.arxiv_2105_14033.ipgm_summed_weighted_bound`,
  `Papers.arxiv_2105_14033.ipgm_inner_cost_sub_le`,
  `Papers.arxiv_2105_14033.ipgm_neg_norm_mul_le_inner_cost_sub`,
  `Papers.arxiv_2105_14033.ipgm_primal_residual_le`,
  `Papers.arxiv_2105_14033.ipgm_abs_inner_cost_sub_le`,
  `Papers.arxiv_2105_14033.ipgm_tendsto_inner_cost`,
  `Papers.arxiv_2105_14033.ipgm_dual_residual_explicit_bound_of_two_le`,
  `Papers.arxiv_2105_14033.ipgm_dual_residual_O_inv_sqrt_mul`,
  `Papers.arxiv_2105_14033.thm_iPGM`.
- `Papers.arxiv_2105_14033.thm_iPGM_linear_stepsize_O_inv_k`,
  `Papers.arxiv_2105_14033.thm_iPGM_sqrt_stepsize_rates`,
  `Papers.arxiv_2105_14033.thm_iPGM_sqrt_stepsize_exact_O_inv_k`,
  `Papers.arxiv_2105_14033.not_O_inv_k_of_inv_sqrt_mul_sqrt`.
- `Papers.arxiv_2105_14033.finTwo_ipgm_witness`.

## Source correspondence

- `iPGM.tex`:
  - `\label{alg-iPGM}`, `\label{eq-iPGM-inexact-conditions}`:
    `Papers.arxiv_2105_14033.IsIpgmStep`, `Papers.arxiv_2105_14033.isIpgmStep_iff_eq_proj`,
    `Papers.arxiv_2105_14033.IsIpgmSeq`.
  - `\label{thm-iPGM}`: `Papers.arxiv_2105_14033.thm_iPGM`,
    `Papers.arxiv_2105_14033.thm_iPGM_linear_stepsize_O_inv_k`,
    `Papers.arxiv_2105_14033.thm_iPGM_sqrt_stepsize_rates`,
    `Papers.arxiv_2105_14033.thm_iPGM_sqrt_stepsize_exact_O_inv_k`,
    `Papers.arxiv_2105_14033.not_O_inv_k_of_inv_sqrt_mul_sqrt`.
- `proof-iPGM.tex`:
  - `\label{lemma-fk}`: `Papers.arxiv_2105_14033.ipgm_step_inner_cost_ge`.
  - `\label{eq-thm-iPGM-1}`–`\label{eq-thm-iPGM-5}`:
    `Papers.arxiv_2105_14033.ipgm_descent_step`, `Papers.arxiv_2105_14033.ipgm_opt_step`,
    `Papers.arxiv_2105_14033.ipgm_weighted_telescoping_step`,
    `Papers.arxiv_2105_14033.ipgm_summed_weighted_bound`,
    `Papers.arxiv_2105_14033.ipgm_inner_cost_sub_le`,
    `Papers.arxiv_2105_14033.ipgm_neg_norm_mul_le_inner_cost_sub`,
    `Papers.arxiv_2105_14033.ipgm_dual_residual_explicit_bound_of_two_le`,
    `Papers.arxiv_2105_14033.ipgm_dual_residual_O_inv_sqrt_mul`.

## Formalization notes

In `iPGM.tex`, the second sentence states that choosing $\sigma_k \ge
O(\sqrt{k}) > 0$ yields $O(1 / k)$ convergence for all three residuals, whereas substituting
$\sigma_k = \sqrt{k}$ directly into the bound $O(1 / \sqrt{k \sigma_k})$ gives $O(k^{-3/4})$ (as
verified in `not_O_inv_k_of_inv_sqrt_mul_sqrt` and `thm_iPGM_sqrt_stepsize_rates`). An $O(1 / k)$
combined rate follows directly from $O(1 / \sqrt{k \sigma_k})$ under linear growth $\sigma_k \ge c
k$ (`thm_iPGM_linear_stepsize_O_inv_k`), and also holds under $\sigma_k \ge c \sqrt{k}$ for exact
projections $\varepsilon_k = 0$ via $\sum_{j=1}^k \sigma_j$-weighted telescoping
(`thm_iPGM_sqrt_stepsize_exact_O_inv_k`).
-/

public section

namespace Papers.arxiv_2105_14033

/-! ### Inexact projected gradient step and sequence predicates -/

section IpgmDefs

variable {n Y : Type*} [Fintype n] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- One iteration of the inexact projected gradient method for standard-form SDP `(A, b, C)`
with step size `σ` and primal tolerance `ε`, advancing from `XPrev` to `(X, y, S)`. -/
def IsIpgmStep (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) (σ ε : ℝ)
    (XPrev X : Matrix.SymmFrobenius n) (y : Y) (S : Matrix.SymmFrobenius n) : Prop :=
  X ∈ ProperCone.psdCone n ∧
    S ∈ ProperCone.psdCone n ∧
    ‖A X - b‖ ≤ ε ∧
    A.adjoint y + S - C - (1 / σ) • (X - XPrev) = 0 ∧
    inner ℝ X S = 0

/-- Definitional equality for `Papers.arxiv_2105_14033.IsIpgmStep`. -/
theorem isIpgmStep_def (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) (σ ε : ℝ)
    (XPrev X : Matrix.SymmFrobenius n) (y : Y) (S : Matrix.SymmFrobenius n) :
    IsIpgmStep A b C σ ε XPrev X y S =
      (X ∈ ProperCone.psdCone n ∧
        S ∈ ProperCone.psdCone n ∧
        ‖A X - b‖ ≤ ε ∧
        A.adjoint y + S - C - (1 / σ) • (X - XPrev) = 0 ∧
        inner ℝ X S = 0) := by
  rfl

/-- Characterization of `Papers.arxiv_2105_14033.IsIpgmStep`. -/
@[simp, grind =] lemma isIpgmStep_iff {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C : Matrix.SymmFrobenius n} {σ ε : ℝ}
    {XPrev X : Matrix.SymmFrobenius n} {y : Y} {S : Matrix.SymmFrobenius n} :
    IsIpgmStep A b C σ ε XPrev X y S ↔
      X ∈ ProperCone.psdCone n ∧
        S ∈ ProperCone.psdCone n ∧
        ‖A X - b‖ ≤ ε ∧
        A.adjoint y + S - C - (1 / σ) • (X - XPrev) = 0 ∧
        inner ℝ X S = 0 := by
  rfl

/-- Primal cone membership from `IsIpgmStep`. -/
theorem IsIpgmStep.mem_psdCone_primal {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C : Matrix.SymmFrobenius n} {σ ε : ℝ}
    {XPrev X : Matrix.SymmFrobenius n} {y : Y} {S : Matrix.SymmFrobenius n}
    (h : IsIpgmStep A b C σ ε XPrev X y S) : X ∈ ProperCone.psdCone n := h.1

/-- Dual slack cone membership from `IsIpgmStep`. -/
theorem IsIpgmStep.mem_psdCone_dual {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C : Matrix.SymmFrobenius n} {σ ε : ℝ}
    {XPrev X : Matrix.SymmFrobenius n} {y : Y} {S : Matrix.SymmFrobenius n}
    (h : IsIpgmStep A b C σ ε XPrev X y S) : S ∈ ProperCone.psdCone n := h.2.1

/-- Primal residual tolerance bound from `IsIpgmStep`. -/
theorem IsIpgmStep.primal_residual_le {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C : Matrix.SymmFrobenius n} {σ ε : ℝ}
    {XPrev X : Matrix.SymmFrobenius n} {y : Y} {S : Matrix.SymmFrobenius n}
    (h : IsIpgmStep A b C σ ε XPrev X y S) : ‖A X - b‖ ≤ ε := h.2.2.1

/-- Approximate primal feasibility from `IsIpgmStep`. -/
theorem IsIpgmStep.mem_approxPrimalFeasible {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C : Matrix.SymmFrobenius n} {σ ε : ℝ}
    {XPrev X : Matrix.SymmFrobenius n} {y : Y} {S : Matrix.SymmFrobenius n}
    (h : IsIpgmStep A b C σ ε XPrev X y S) : X ∈ approxPrimalFeasible A b ε := ⟨h.1, h.2.2.1⟩

/-- Dual stationarity zero-residual equation from `IsIpgmStep`. -/
theorem IsIpgmStep.dual_stationarity_eq_zero {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C : Matrix.SymmFrobenius n} {σ ε : ℝ}
    {XPrev X : Matrix.SymmFrobenius n} {y : Y} {S : Matrix.SymmFrobenius n}
    (h : IsIpgmStep A b C σ ε XPrev X y S) :
    A.adjoint y + S - C - (1 / σ) • (X - XPrev) = 0 := h.2.2.2.1

/-- Dual residual identity `A.adjoint y + S - C = (1 / σ) • (X - XPrev)` from `IsIpgmStep`. -/
theorem IsIpgmStep.dual_residual_eq {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C : Matrix.SymmFrobenius n} {σ ε : ℝ}
    {XPrev X : Matrix.SymmFrobenius n} {y : Y} {S : Matrix.SymmFrobenius n}
    (h : IsIpgmStep A b C σ ε XPrev X y S) :
    A.adjoint y + S - C = (1 / σ) • (X - XPrev) := sub_eq_zero.mp h.2.2.2.1

/-- Cost representation `C = A.adjoint y + S - (1 / σ) • (X - XPrev)` from `IsIpgmStep`. -/
theorem IsIpgmStep.cost_eq {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C : Matrix.SymmFrobenius n} {σ ε : ℝ}
    {XPrev X : Matrix.SymmFrobenius n} {y : Y} {S : Matrix.SymmFrobenius n}
    (h : IsIpgmStep A b C σ ε XPrev X y S) :
    C = A.adjoint y + S - (1 / σ) • (X - XPrev) := by
  have hres := h.dual_residual_eq
  calc C = (A.adjoint y + S) - (A.adjoint y + S - C) := by abel
    _ = A.adjoint y + S - (1 / σ) • (X - XPrev) := by rw [hres]

/-- Norm of the dual residual `‖A.adjoint y + S - C‖ = (1 / σ) * ‖X - XPrev‖` for `0 < σ`. -/
theorem IsIpgmStep.norm_dual_residual {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C : Matrix.SymmFrobenius n} {σ ε : ℝ}
    {XPrev X : Matrix.SymmFrobenius n} {y : Y} {S : Matrix.SymmFrobenius n}
    (h : IsIpgmStep A b C σ ε XPrev X y S) (hσ : 0 < σ) :
    ‖A.adjoint y + S - C‖ = (1 / σ) * ‖X - XPrev‖ := by
  rw [h.dual_residual_eq, norm_smul, Real.norm_of_nonneg (by positivity)]

/-- Complementary slackness `inner ℝ X S = 0` from `IsIpgmStep`. -/
theorem IsIpgmStep.inner_eq_zero {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C : Matrix.SymmFrobenius n} {σ ε : ℝ}
    {XPrev X : Matrix.SymmFrobenius n} {y : Y} {S : Matrix.SymmFrobenius n}
    (h : IsIpgmStep A b C σ ε XPrev X y S) : inner ℝ X S = 0 := h.2.2.2.2

/-- Moreau projection characterization of an inexact projected gradient step for `0 < σ`:
`IsIpgmStep` holds if and only if `X` is the PSD-cone projection of
`XPrev + σ • (A.adjoint y - C)`, `S` is the rescaled projection residual, and `‖A X - b‖ ≤ ε`. -/
theorem isIpgmStep_iff_eq_proj {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C : Matrix.SymmFrobenius n} {σ ε : ℝ}
    {XPrev X : Matrix.SymmFrobenius n} {y : Y} {S : Matrix.SymmFrobenius n}
    (hσ : 0 < σ) :
    IsIpgmStep A b C σ ε XPrev X y S ↔
      X = (ProperCone.psdCone n).proj (XPrev + σ • (A.adjoint y - C)) ∧
        S = (1 / σ) • (X - (XPrev + σ • (A.adjoint y - C))) ∧
        ‖A X - b‖ ≤ ε := by
  set Z : Matrix.SymmFrobenius n := XPrev + σ • (A.adjoint y - C)
  have hσne : σ ≠ 0 := hσ.ne'
  refine ⟨fun h ↦ ?_, fun ⟨hX, hS, hε⟩ ↦ ?_⟩
  · have hZX : Z - X = -(σ • S) := by
      have hres := congrArg (σ • ·) h.dual_residual_eq
      rw [smul_smul, mul_one_div_cancel hσne, one_smul] at hres
      have hlin : σ • (A.adjoint y + S - C) = σ • (A.adjoint y - C) + σ • S := by
        rw [show A.adjoint y + S - C = (A.adjoint y - C) + S by abel, smul_add]
      rw [hlin] at hres
      calc Z - X = -(X - XPrev) + σ • (A.adjoint y - C) := by dsimp only [Z]; abel
        _ = -(σ • (A.adjoint y - C) + σ • S) + σ • (A.adjoint y - C) := by rw [← hres]
        _ = -(σ • S) := by abel
    have hXproj : X = (ProperCone.psdCone n).proj Z := by
      rw [ProperCone.eq_proj_iff]
      refine ⟨h.1, ?_, ?_⟩
      · rw [hZX, inner_neg_left, inner_smul_left, RCLike.conj_to_real, real_inner_comm, h.2.2.2.2,
          mul_zero, neg_zero]
      · rw [ProperCone.mem_polar_psdCone_iff, hZX, neg_neg]
        exact (ProperCone.psdCone n).smul_mem h.2.1 hσ.le
    have hSeq : S = (1 / σ) • (X - Z) := by
      have hXZ : X - Z = σ • S := by
        calc X - Z = -(Z - X) := by abel
          _ = σ • S := by rw [hZX, neg_neg]
      rw [hXZ, smul_smul, one_div_mul_cancel hσne, one_smul]
    exact ⟨hXproj, hSeq, h.2.2.1⟩
  · obtain ⟨hXmem, hinner, hpolar⟩ := ProperCone.eq_proj_iff.mp hX
    have hXZmem : X - Z ∈ ProperCone.psdCone n := by
      have hneg : -(Z - X) ∈ ProperCone.psdCone n := ProperCone.mem_polar_psdCone_iff.mp hpolar
      rwa [neg_sub] at hneg
    have hSmem : S ∈ ProperCone.psdCone n := hS ▸ (ProperCone.psdCone n).smul_mem hXZmem
      (by positivity)
    have hstat : A.adjoint y + S - C - (1 / σ) • (X - XPrev) = 0 := by
      have hXZ : X - Z = (X - XPrev) - σ • (A.adjoint y - C) := by dsimp only [Z]; abel
      rw [hS, hXZ, smul_sub, smul_smul, one_div_mul_cancel hσne, one_smul]
      abel
    have hcompl : inner ℝ X S = 0 := by
      rw [hS, inner_smul_right, real_inner_comm, show X - Z = -(Z - X) by abel,
        inner_neg_left, hinner, neg_zero, mul_zero]
    exact ⟨hXmem, hSmem, hε, hstat, hcompl⟩

/-- A sequence `(X, y, S)` generated by the inexact projected gradient method with positive
nondecreasing step sizes `σ` and nonnegative tolerances `ε` such that `k ↦ k * ε k` is summable.
-/
def IsIpgmSeq (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) (σ ε : ℕ → ℝ)
    (X : ℕ → Matrix.SymmFrobenius n) (y : ℕ → Y)
    (S : ℕ → Matrix.SymmFrobenius n) : Prop :=
  X 0 ∈ ProperCone.psdCone n ∧
    S 0 ∈ ProperCone.psdCone n ∧
    0 < σ 0 ∧
    Monotone σ ∧
    (∀ k, 0 ≤ ε k) ∧
    Summable (fun k : ℕ ↦ (k : ℝ) * ε k) ∧
    ∀ k, 1 ≤ k → IsIpgmStep A b C (σ k) (ε k) (X (k - 1)) (X k) (y k) (S k)

/-- Definitional equality for `Papers.arxiv_2105_14033.IsIpgmSeq`. -/
theorem isIpgmSeq_def (A : Matrix.SymmFrobenius n →L[ℝ] Y) (b : Y)
    (C : Matrix.SymmFrobenius n) (σ ε : ℕ → ℝ)
    (X : ℕ → Matrix.SymmFrobenius n) (y : ℕ → Y)
    (S : ℕ → Matrix.SymmFrobenius n) :
    IsIpgmSeq A b C σ ε X y S =
      (X 0 ∈ ProperCone.psdCone n ∧
        S 0 ∈ ProperCone.psdCone n ∧
        0 < σ 0 ∧
        Monotone σ ∧
        (∀ k, 0 ≤ ε k) ∧
        Summable (fun k : ℕ ↦ (k : ℝ) * ε k) ∧
        ∀ k, 1 ≤ k → IsIpgmStep A b C (σ k) (ε k) (X (k - 1)) (X k) (y k) (S k)) := by
  rfl

/-- Characterization of `Papers.arxiv_2105_14033.IsIpgmSeq`. -/
@[simp, grind =] lemma isIpgmSeq_iff {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C : Matrix.SymmFrobenius n} {σ ε : ℕ → ℝ}
    {X : ℕ → Matrix.SymmFrobenius n} {y : ℕ → Y}
    {S : ℕ → Matrix.SymmFrobenius n} :
    IsIpgmSeq A b C σ ε X y S ↔
      X 0 ∈ ProperCone.psdCone n ∧
        S 0 ∈ ProperCone.psdCone n ∧
        0 < σ 0 ∧
        Monotone σ ∧
        (∀ k, 0 ≤ ε k) ∧
        Summable (fun k : ℕ ↦ (k : ℝ) * ε k) ∧
        ∀ k, 1 ≤ k → IsIpgmStep A b C (σ k) (ε k) (X (k - 1)) (X k) (y k) (S k) := by
  rfl

/-- Every step size `σ k` of an iPGM sequence is strictly positive. -/
theorem IsIpgmSeq.sigma_pos {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C : Matrix.SymmFrobenius n} {σ ε : ℕ → ℝ} {X : ℕ → Matrix.SymmFrobenius n}
    {y : ℕ → Y} {S : ℕ → Matrix.SymmFrobenius n}
    (h : IsIpgmSeq A b C σ ε X y S) (k : ℕ) : 0 < σ k :=
  h.2.2.1.trans_le (h.2.2.2.1 (Nat.zero_le k))

/-- Extract the step predicate at iteration `k ≥ 1` from `IsIpgmSeq`. -/
theorem IsIpgmSeq.step {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C : Matrix.SymmFrobenius n} {σ ε : ℕ → ℝ} {X : ℕ → Matrix.SymmFrobenius n}
    {y : ℕ → Y} {S : ℕ → Matrix.SymmFrobenius n}
    (h : IsIpgmSeq A b C σ ε X y S) {k : ℕ} (hk : 1 ≤ k) :
    IsIpgmStep A b C (σ k) (ε k) (X (k - 1)) (X k) (y k) (S k) :=
  h.2.2.2.2.2.2 k hk

/-- Every primal iterate `X k` of an iPGM sequence lies in `ProperCone.psdCone n`. -/
theorem IsIpgmSeq.mem_psdCone_primal {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C : Matrix.SymmFrobenius n} {σ ε : ℕ → ℝ} {X : ℕ → Matrix.SymmFrobenius n}
    {y : ℕ → Y} {S : ℕ → Matrix.SymmFrobenius n}
    (h : IsIpgmSeq A b C σ ε X y S) : ∀ k, X k ∈ ProperCone.psdCone n
  | 0 => h.1
  | k + 1 => (h.step (Nat.succ_pos k)).1

/-- Every dual slack iterate `S k` of an iPGM sequence lies in `ProperCone.psdCone n`. -/
theorem IsIpgmSeq.mem_psdCone_dual {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C : Matrix.SymmFrobenius n} {σ ε : ℕ → ℝ} {X : ℕ → Matrix.SymmFrobenius n}
    {y : ℕ → Y} {S : ℕ → Matrix.SymmFrobenius n}
    (h : IsIpgmSeq A b C σ ε X y S) : ∀ k, S k ∈ ProperCone.psdCone n
  | 0 => h.2.1
  | k + 1 => (h.step (Nat.succ_pos k)).2.1

/-- Every primal tolerance `ε k` of an iPGM sequence is nonnegative. -/
theorem IsIpgmSeq.eps_nonneg {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C : Matrix.SymmFrobenius n} {σ ε : ℕ → ℝ} {X : ℕ → Matrix.SymmFrobenius n}
    {y : ℕ → Y} {S : ℕ → Matrix.SymmFrobenius n}
    (h : IsIpgmSeq A b C σ ε X y S) (k : ℕ) : 0 ≤ ε k := h.2.2.2.2.1 k

/-- Summability of `k ↦ (k : ℝ) * ε k` for an iPGM sequence. -/
theorem IsIpgmSeq.summable_mul_eps {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C : Matrix.SymmFrobenius n} {σ ε : ℕ → ℝ} {X : ℕ → Matrix.SymmFrobenius n}
    {y : ℕ → Y} {S : ℕ → Matrix.SymmFrobenius n}
    (h : IsIpgmSeq A b C σ ε X y S) : Summable (fun k : ℕ ↦ (k : ℝ) * ε k) :=
  h.2.2.2.2.2.1

/-- Nonnegativity of the infinite sum `∑' k, (k : ℝ) * ε k` for an iPGM sequence. -/
theorem IsIpgmSeq.tsum_mul_eps_nonneg {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C : Matrix.SymmFrobenius n} {σ ε : ℕ → ℝ} {X : ℕ → Matrix.SymmFrobenius n}
    {y : ℕ → Y} {S : ℕ → Matrix.SymmFrobenius n}
    (h : IsIpgmSeq A b C σ ε X y S) : 0 ≤ ∑' k : ℕ, (k : ℝ) * ε k :=
  tsum_nonneg fun k ↦ mul_nonneg (Nat.cast_nonneg k) (h.eps_nonneg k)

/-- Tail-shift constructor: if a sequence satisfies cone membership at index `k₀`, positive
nondecreasing step sizes `σ`, nonnegative tolerances `ε` with `k ↦ k * ε k` summable, and the
iPGM step condition at all indices `k₀ + k` for `k ≥ 1`, then the `k₀`-shifted tail is an
`IsIpgmSeq`. -/
theorem isIpgmSeq_shift_of_steps
    {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y} {C : Matrix.SymmFrobenius n}
    {σ ε : ℕ → ℝ} {X : ℕ → Matrix.SymmFrobenius n} {y : ℕ → Y}
    {S : ℕ → Matrix.SymmFrobenius n} {k₀ : ℕ}
    (hXk₀ : X k₀ ∈ ProperCone.psdCone n) (hSk₀ : S k₀ ∈ ProperCone.psdCone n)
    (hσ0 : 0 < σ 0) (hσMono : Monotone σ)
    (hεNonneg : ∀ k, 0 ≤ ε k) (hεSum : Summable (fun k : ℕ ↦ (k : ℝ) * ε k))
    (hsteps : ∀ k, 1 ≤ k →
      IsIpgmStep A b C (σ (k₀ + k)) (ε (k₀ + k))
        (X (k₀ + k - 1)) (X (k₀ + k)) (y (k₀ + k)) (S (k₀ + k))) :
    IsIpgmSeq A b C (fun j ↦ σ (k₀ + j)) (fun j ↦ ε (k₀ + j))
      (fun j ↦ X (k₀ + j)) (fun j ↦ y (k₀ + j)) (fun j ↦ S (k₀ + j)) := by
  refine ⟨by simpa using hXk₀, by simpa using hSk₀,
    hσ0.trans_le (hσMono (Nat.zero_le (k₀ + 0))),
    fun a b hab ↦ hσMono (Nat.add_le_add_left hab k₀),
    fun j ↦ hεNonneg (k₀ + j), ?_, ?_⟩
  · have hsum_shift : Summable (fun j : ℕ ↦ ((k₀ + j : ℕ) : ℝ) * ε (k₀ + j)) := by
      have h := (summable_nat_add_iff (f := fun k : ℕ ↦ (k : ℝ) * ε k) k₀).mpr hεSum
      convert h using 1
      ext j
      simp [Nat.add_comm]
    refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (Nat.cast_nonneg j) (hεNonneg (k₀ + j)))
      (fun j ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_add_left j k₀))
        (hεNonneg (k₀ + j))) hsum_shift
  · intro k hk
    dsimp only
    have hidx : k₀ + (k - 1) = k₀ + k - 1 := by omega
    rw [hidx]
    exact hsteps k hk

/-- Any tail `j ↦ (X (k₀ + j), y (k₀ + j), S (k₀ + j))` of an iPGM sequence is itself an iPGM
sequence with shifted parameters `j ↦ σ (k₀ + j)` and `j ↦ ε (k₀ + j)`. -/
theorem IsIpgmSeq.shift
    {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y} {C : Matrix.SymmFrobenius n}
    {σ ε : ℕ → ℝ} {X : ℕ → Matrix.SymmFrobenius n} {y : ℕ → Y}
    {S : ℕ → Matrix.SymmFrobenius n}
    (hseq : IsIpgmSeq A b C σ ε X y S) (k₀ : ℕ) :
    IsIpgmSeq A b C (fun j ↦ σ (k₀ + j)) (fun j ↦ ε (k₀ + j))
      (fun j ↦ X (k₀ + j)) (fun j ↦ y (k₀ + j)) (fun j ↦ S (k₀ + j)) :=
  isIpgmSeq_shift_of_steps (hseq.mem_psdCone_primal k₀) (hseq.mem_psdCone_dual k₀)
    hseq.2.2.1 hseq.2.2.2.1 hseq.2.2.2.2.1 hseq.2.2.2.2.2.1
    fun k hk ↦ hseq.step (by omega)

end IpgmDefs

/-! ### Fundamental one-step inequality and global convergence analysis -/

section IpgmConvergence

variable {n Y : Type*} [Fintype n] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Fundamental one-step objective inequality for an iPGM iteration against any test matrix
`X ∈ ProperCone.psdCone n`. -/
theorem ipgm_step_inner_cost_ge
    {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C XPrev Xk : Matrix.SymmFrobenius n} {yk : Y} {Sk : Matrix.SymmFrobenius n}
    {σ ε : ℝ} (hstep : IsIpgmStep A b C σ ε XPrev Xk yk Sk)
    {X : Matrix.SymmFrobenius n} (hX : X ∈ ProperCone.psdCone n) :
    (1 / σ) * ‖Xk - XPrev‖ ^ 2 + (1 / σ) * inner ℝ (XPrev - X) (Xk - XPrev) +
      inner ℝ (A.adjoint yk) (X - Xk) ≤ inner ℝ C (X - Xk) := by
  have hSX_nonneg : 0 ≤ inner ℝ Sk X :=
    ProperCone.inner_nonneg_of_mem_psdCone hstep.mem_psdCone_dual hX
  have hSXk : inner ℝ Sk Xk = 0 := by rw [real_inner_comm]; exact hstep.inner_eq_zero
  have hsplit : inner ℝ (Xk - XPrev) (Xk - X) =
      ‖Xk - XPrev‖ ^ 2 + inner ℝ (XPrev - X) (Xk - XPrev) := by
    rw [show Xk - X = (Xk - XPrev) + (XPrev - X) by abel, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_comm (Xk - XPrev)]
  have hC : inner ℝ C (X - Xk) =
      (1 / σ) * ‖Xk - XPrev‖ ^ 2 + (1 / σ) * inner ℝ (XPrev - X) (Xk - XPrev) +
        inner ℝ (A.adjoint yk) (X - Xk) + inner ℝ Sk X := by
    rw [hstep.cost_eq, inner_sub_left, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      inner_sub_right Sk X Xk, hSXk, sub_zero, show X - Xk = -(Xk - X) by abel,
      inner_neg_right (Xk - XPrev), hsplit, neg_sub]
    ring
  linarith

/-- One-step descent inequality obtained by evaluating the fundamental inequality at `XPrev`. -/
theorem ipgm_descent_step
    {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C XPrev Xk : Matrix.SymmFrobenius n} {yk : Y} {Sk : Matrix.SymmFrobenius n}
    {σ ε : ℝ} (hstep : IsIpgmStep A b C σ ε XPrev Xk yk Sk)
    (hXPrev : XPrev ∈ ProperCone.psdCone n) :
    (1 / σ) * ‖Xk - XPrev‖ ^ 2 + inner ℝ (A.adjoint yk) (XPrev - Xk) ≤
      inner ℝ C (XPrev - Xk) := by
  simpa [sub_self, inner_zero_left] using ipgm_step_inner_cost_ge hstep hXPrev

/-- One-step optimality inequality obtained by evaluating the fundamental inequality at `XStar`. -/
theorem ipgm_opt_step
    {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C XPrev Xk XStar : Matrix.SymmFrobenius n} {yk : Y} {Sk : Matrix.SymmFrobenius n}
    {σ ε : ℝ} (hstep : IsIpgmStep A b C σ ε XPrev Xk yk Sk)
    (hXStar : XStar ∈ ProperCone.psdCone n) :
    (1 / σ) * ‖Xk - XPrev‖ ^ 2 +
      (1 / σ) * inner ℝ (XPrev - XStar) (Xk - XPrev) -
      inner ℝ (A.adjoint yk) (Xk - XStar) ≤
      inner ℝ C (XStar - Xk) := by
  have h := ipgm_step_inner_cost_ge hstep hXStar
  have hneg : inner ℝ (A.adjoint yk) (XStar - Xk) = -inner ℝ (A.adjoint yk) (Xk - XStar) := by
    rw [← neg_sub Xk XStar, inner_neg_right]
  linarith

/-- Weighted telescoping step inequality combining `(k - 1)` times the descent step with the
optimality step for `k ≥ 1` and `0 < σPrev ≤ σk`. -/
theorem ipgm_weighted_telescoping_step
    {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C XPrev Xk XStar : Matrix.SymmFrobenius n} {yk : Y} {Sk : Matrix.SymmFrobenius n}
    {σPrev σk εk : ℝ} {k : ℕ} (hk : 1 ≤ k) (hσPrev : 0 < σPrev) (hσMono : σPrev ≤ σk)
    (hstep : IsIpgmStep A b C σk εk XPrev Xk yk Sk)
    (hXPrev : XPrev ∈ ProperCone.psdCone n)
    (hXStar : XStar ∈ ProperCone.psdCone n) (hAXStar : A XStar = b) :
    (1 / (2 * σk)) * ‖Xk - XStar‖ ^ 2 - (1 / (2 * σPrev)) * ‖XPrev - XStar‖ ^ 2 +
      inner ℝ yk (((k : ℝ) - 1) • (A XPrev - b) - (k : ℝ) • (A Xk - b)) ≤
      ((k : ℝ) - 1) * inner ℝ C (XPrev - XStar) - (k : ℝ) * inner ℝ C (Xk - XStar) := by
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hσk : 0 < σk := hσPrev.trans_le hσMono
  have h1 := ipgm_descent_step hstep hXPrev
  have h2 := ipgm_opt_step hstep hXStar
  have hcomb :
      ((k : ℝ) / σk) * ‖Xk - XPrev‖ ^ 2 +
        (1 / σk) * inner ℝ (XPrev - XStar) (Xk - XPrev) +
        (((k : ℝ) - 1) * inner ℝ (A.adjoint yk) (XPrev - Xk) -
          inner ℝ (A.adjoint yk) (Xk - XStar)) ≤
        ((k : ℝ) - 1) * inner ℝ C (XPrev - Xk) + inner ℝ C (XStar - Xk) := by
    have hm := mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr hk_real)
    have hcoeff : ((k : ℝ) - 1) * (1 / σk) + 1 / σk = (k : ℝ) / σk := by ring
    nlinarith
  set ePrev : Matrix.SymmFrobenius n := XPrev - XStar
  set ek : Matrix.SymmFrobenius n := Xk - XStar
  have heDiff : Xk - XPrev = ek - ePrev := by dsimp only [ek, ePrev]; abel
  have hquad_id :
      (k : ℝ) * ‖ek - ePrev‖ ^ 2 + inner ℝ ePrev (ek - ePrev) =
        ((2 * (k : ℝ) - 1) / 2) * ‖ek - ePrev‖ ^ 2 +
          (1 / 2) * ‖ek‖ ^ 2 - (1 / 2) * ‖ePrev‖ ^ 2 := by
    have hnsq := norm_sub_sq_real ek ePrev
    have hinner_diff : inner ℝ ePrev (ek - ePrev) = inner ℝ ek ePrev - ‖ePrev‖ ^ 2 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
    rw [hinner_diff]
    nlinarith
  have hquad_ge :
      (1 / (2 * σk)) * ‖ek‖ ^ 2 - (1 / (2 * σPrev)) * ‖ePrev‖ ^ 2 ≤
        ((k : ℝ) / σk) * ‖Xk - XPrev‖ ^ 2 + (1 / σk) * inner ℝ ePrev (Xk - XPrev) := by
    have hinv_le : 1 / (2 * σk) ≤ 1 / (2 * σPrev) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hnonneg_extra : 0 ≤ ((2 * (k : ℝ) - 1) / 2) * ‖ek - ePrev‖ ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg _)
    have hmul_inv :
        (1 / σk) * ((1 / 2) * ‖ek‖ ^ 2 - (1 / 2) * ‖ePrev‖ ^ 2) ≤
          (1 / σk) * ((k : ℝ) * ‖ek - ePrev‖ ^ 2 + inner ℝ ePrev (ek - ePrev)) :=
      mul_le_mul_of_nonneg_left (by linarith [hquad_id, hnonneg_extra]) (by positivity)
    have hprev_le : -(1 / (2 * σPrev)) * ‖ePrev‖ ^ 2 ≤ -(1 / (2 * σk)) * ‖ePrev‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_right hinv_le (sq_nonneg ‖ePrev‖)
      linarith
    rw [heDiff]
    have hring1 :
        (1 / σk) * ((1 / 2) * ‖ek‖ ^ 2 - (1 / 2) * ‖ePrev‖ ^ 2) =
          (1 / (2 * σk)) * ‖ek‖ ^ 2 - (1 / (2 * σk)) * ‖ePrev‖ ^ 2 := by ring
    have hring2 :
        (1 / σk) * ((k : ℝ) * ‖ek - ePrev‖ ^ 2 + inner ℝ ePrev (ek - ePrev)) =
          ((k : ℝ) / σk) * ‖ek - ePrev‖ ^ 2 + (1 / σk) * inner ℝ ePrev (ek - ePrev) := by ring
    linarith
  have hC_eq :
      ((k : ℝ) - 1) * inner ℝ C (XPrev - Xk) + inner ℝ C (XStar - Xk) =
        ((k : ℝ) - 1) * inner ℝ C ePrev - (k : ℝ) * inner ℝ C ek := by
    have h1eq : inner ℝ C (XPrev - Xk) = inner ℝ C ePrev - inner ℝ C ek := by
      rw [show XPrev - Xk = ePrev - ek by dsimp only [ePrev, ek]; abel, inner_sub_right]
    have h2eq : inner ℝ C (XStar - Xk) = -inner ℝ C ek := by
      rw [show XStar - Xk = -ek by dsimp only [ek]; abel, inner_neg_right]
    rw [h1eq, h2eq]
    ring
  have hy_eq :
      ((k : ℝ) - 1) * inner ℝ (A.adjoint yk) (XPrev - Xk) -
        inner ℝ (A.adjoint yk) (Xk - XStar) =
        inner ℝ yk (((k : ℝ) - 1) • (A XPrev - b) - (k : ℝ) • (A Xk - b)) := by
    have h1eq : inner ℝ (A.adjoint yk) (XPrev - Xk) =
        inner ℝ yk (A XPrev - b) - inner ℝ yk (A Xk - b) := by
      rw [ContinuousLinearMap.adjoint_inner_left, map_sub,
        show A XPrev - A Xk = (A XPrev - b) - (A Xk - b) by abel, inner_sub_right]
    have h2eq : inner ℝ (A.adjoint yk) (Xk - XStar) = inner ℝ yk (A Xk - b) := by
      rw [ContinuousLinearMap.adjoint_inner_left, map_sub, hAXStar]
    rw [h1eq, h2eq]
    rw [inner_sub_right yk (((k : ℝ) - 1) • (A XPrev - b)), inner_smul_right, inner_smul_right]
    ring
  linarith

private lemma ipgm_telescoping_sum_raw
    {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y} {C XStar : Matrix.SymmFrobenius n}
    {σ ε : ℕ → ℝ} {X : ℕ → Matrix.SymmFrobenius n} {y : ℕ → Y}
    {S : ℕ → Matrix.SymmFrobenius n}
    (hseq : IsIpgmSeq A b C σ ε X y S)
    (hXStar : XStar ∈ ProperCone.psdCone n) (hAXStar : A XStar = b) :
    ∀ k : ℕ,
      (1 / (2 * σ k)) * ‖X k - XStar‖ ^ 2 - (1 / (2 * σ 0)) * ‖X 0 - XStar‖ ^ 2 +
        ∑ i ∈ Finset.Icc 1 k,
          inner ℝ (y i) (((i : ℝ) - 1) • (A (X (i - 1)) - b) - (i : ℝ) • (A (X i) - b)) ≤
        -(k : ℝ) * inner ℝ C (X k - XStar)
  | 0 => by simp
  | k + 1 => by
    have ih := ipgm_telescoping_sum_raw hseq hXStar hAXStar k
    have hstep := ipgm_weighted_telescoping_step (k := k + 1) (Nat.succ_pos k)
      (hseq.sigma_pos k) (hseq.2.2.2.1 (Nat.le_succ k)) (hseq.step (Nat.succ_pos k))
      (hseq.mem_psdCone_primal k) hXStar hAXStar
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
      add_sub_cancel_right] at hstep ⊢
    linarith

private lemma ipgm_dual_error_sum_ge
    {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y} {C : Matrix.SymmFrobenius n}
    {σ ε : ℕ → ℝ} {X : ℕ → Matrix.SymmFrobenius n} {y : ℕ → Y}
    {S : ℕ → Matrix.SymmFrobenius n} {M : ℝ}
    (hseq : IsIpgmSeq A b C σ ε X y S) (hM : ∀ k, ‖y k‖ ≤ M) (k : ℕ) :
    -(2 * M * ∑ i ∈ Finset.Icc 1 k, (i : ℝ) * ε i) ≤
      ∑ i ∈ Finset.Icc 1 k,
        inner ℝ (y i) (((i : ℝ) - 1) • (A (X (i - 1)) - b) - (i : ℝ) • (A (X i) - b)) := by
  have hM0 : 0 ≤ M := (norm_nonneg (y 0)).trans (hM 0)
  have hterm : ∀ i ∈ Finset.Icc 1 k,
      -(M * (((i - 1 : ℕ) : ℝ) * ε (i - 1) + (i : ℝ) * ε i)) ≤
        inner ℝ (y i) (((i : ℝ) - 1) • (A (X (i - 1)) - b) - (i : ℝ) • (A (X i) - b)) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hcs := (abs_le.mp (abs_real_inner_le_norm (y i)
      (((i : ℝ) - 1) • (A (X (i - 1)) - b) - (i : ℝ) • (A (X i) - b)))).1
    have hnorm_le :
        ‖((i : ℝ) - 1) • (A (X (i - 1)) - b) - (i : ℝ) • (A (X i) - b)‖ ≤
          ((i - 1 : ℕ) : ℝ) * ε (i - 1) + (i : ℝ) * ε i := by
      have hri : ‖A (X i) - b‖ ≤ ε i := (hseq.step hi1).primal_residual_le
      by_cases hiEq : i = 1
      · subst hiEq
        simp only [Nat.cast_one, sub_self, zero_smul, zero_sub, norm_neg, one_smul,
          Nat.sub_self, Nat.cast_zero, zero_mul, zero_add, one_mul]
        exact hri
      · have hrPrev : ‖A (X (i - 1)) - b‖ ≤ ε (i - 1) := (hseq.step (by omega)).primal_residual_le
        have hcast : ((i - 1 : ℕ) : ℝ) = (i : ℝ) - 1 := by rw [Nat.cast_sub hi1, Nat.cast_one]
        calc ‖((i : ℝ) - 1) • (A (X (i - 1)) - b) - (i : ℝ) • (A (X i) - b)‖
            ≤ ‖((i : ℝ) - 1) • (A (X (i - 1)) - b)‖ + ‖(i : ℝ) • (A (X i) - b)‖ :=
              norm_sub_le _ _
          _ = ((i - 1 : ℕ) : ℝ) * ‖A (X (i - 1)) - b‖ + (i : ℝ) * ‖A (X i) - b‖ := by
              rw [norm_smul, norm_smul, ← hcast, Real.norm_of_nonneg (Nat.cast_nonneg _),
                Real.norm_of_nonneg (Nat.cast_nonneg _)]
          _ ≤ ((i - 1 : ℕ) : ℝ) * ε (i - 1) + (i : ℝ) * ε i :=
              add_le_add (mul_le_mul_of_nonneg_left hrPrev (Nat.cast_nonneg _))
                (mul_le_mul_of_nonneg_left hri (Nat.cast_nonneg _))
    have hmul :
        ‖y i‖ * ‖((i : ℝ) - 1) • (A (X (i - 1)) - b) - (i : ℝ) • (A (X i) - b)‖ ≤
          M * (((i - 1 : ℕ) : ℝ) * ε (i - 1) + (i : ℝ) * ε i) :=
      mul_le_mul (hM i) hnorm_le (norm_nonneg _) hM0
    linarith
  have hsum_exact : ∀ t : ℕ,
      ∑ i ∈ Finset.Icc 1 t, ((i - 1 : ℕ) : ℝ) * ε (i - 1) + (t : ℝ) * ε t =
        ∑ i ∈ Finset.Icc 1 t, (i : ℝ) * ε i := by
    intro t
    induction t with
    | zero => simp
    | succ r ihr =>
      have hIcc' : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc', Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      simp only [Nat.add_sub_cancel]
      linarith
  have hshift_le :
      ∑ i ∈ Finset.Icc 1 k, ((i - 1 : ℕ) : ℝ) * ε (i - 1) ≤
        ∑ i ∈ Finset.Icc 1 k, (i : ℝ) * ε i := by
    have hlast : 0 ≤ (k : ℝ) * ε k := mul_nonneg (Nat.cast_nonneg _) (hseq.eps_nonneg _)
    linarith [hsum_exact k]
  calc -(2 * M * ∑ i ∈ Finset.Icc 1 k, (i : ℝ) * ε i)
      ≤ -(M * (∑ i ∈ Finset.Icc 1 k, ((i - 1 : ℕ) : ℝ) * ε (i - 1) +
          ∑ i ∈ Finset.Icc 1 k, (i : ℝ) * ε i)) := by nlinarith
    _ = ∑ i ∈ Finset.Icc 1 k, -(M * (((i - 1 : ℕ) : ℝ) * ε (i - 1) + (i : ℝ) * ε i)) := by
        rw [← Finset.sum_add_distrib, Finset.mul_sum, ← Finset.sum_neg_distrib]
    _ ≤ ∑ i ∈ Finset.Icc 1 k,
          inner ℝ (y i) (((i : ℝ) - 1) • (A (X (i - 1)) - b) - (i : ℝ) • (A (X i) - b)) :=
        Finset.sum_le_sum hterm

/-- Summed weighted energy bound for an iPGM sequence with uniformly bounded dual iterates. -/
theorem ipgm_summed_weighted_bound
    {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C XStar : Matrix.SymmFrobenius n} {yStar : Y} {SStar : Matrix.SymmFrobenius n}
    {σ ε : ℕ → ℝ} {X : ℕ → Matrix.SymmFrobenius n} {y : ℕ → Y}
    {S : ℕ → Matrix.SymmFrobenius n} {M : ℝ}
    (hseq : IsIpgmSeq A b C σ ε X y S)
    (hKKT : IsSdpKKT A b C XStar yStar SStar)
    (hM : ∀ k, ‖y k‖ ≤ M) (k : ℕ) :
    (1 / (2 * σ k)) * ‖X k - XStar‖ ^ 2 - (1 / (2 * σ 0)) * ‖X 0 - XStar‖ ^ 2 -
      2 * M * ∑ i ∈ Finset.Icc 1 k, (i : ℝ) * ε i ≤
      -(k : ℝ) * inner ℝ C (X k - XStar) := by
  linarith [ipgm_telescoping_sum_raw hseq hKKT.2.2.2.1 hKKT.1 k, ipgm_dual_error_sum_ge hseq hM k]

/-- Non-asymptotic upper bound on the primal objective gap `inner ℝ C (X k - XStar)` for `k ≥ 1`.
-/
theorem ipgm_inner_cost_sub_le
    {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C XStar : Matrix.SymmFrobenius n} {yStar : Y} {SStar : Matrix.SymmFrobenius n}
    {σ ε : ℕ → ℝ} {X : ℕ → Matrix.SymmFrobenius n} {y : ℕ → Y}
    {S : ℕ → Matrix.SymmFrobenius n} {M : ℝ}
    (hseq : IsIpgmSeq A b C σ ε X y S)
    (hKKT : IsSdpKKT A b C XStar yStar SStar)
    (hM : ∀ k, ‖y k‖ ≤ M) {k : ℕ} (hk : 1 ≤ k) :
    inner ℝ C (X k - XStar) ≤
      (1 / (k : ℝ)) * ((1 / (2 * σ 0)) * ‖X 0 - XStar‖ ^ 2 +
        2 * M * ∑ i ∈ Finset.Icc 1 k, (i : ℝ) * ε i) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbound := ipgm_summed_weighted_bound hseq hKKT hM k
  have hquad_nonneg : 0 ≤ (1 / (2 * σ k)) * ‖X k - XStar‖ ^ 2 := by
    have := hseq.sigma_pos k; positivity
  have hmul : (k : ℝ) * inner ℝ C (X k - XStar) ≤
      (1 / (2 * σ 0)) * ‖X 0 - XStar‖ ^ 2 + 2 * M * ∑ i ∈ Finset.Icc 1 k, (i : ℝ) * ε i := by
    linarith
  calc inner ℝ C (X k - XStar)
      = (1 / (k : ℝ)) * ((k : ℝ) * inner ℝ C (X k - XStar)) := by
          rw [← mul_assoc, one_div_mul_cancel hk_pos.ne', one_mul]
    _ ≤ (1 / (k : ℝ)) * ((1 / (2 * σ 0)) * ‖X 0 - XStar‖ ^ 2 +
          2 * M * ∑ i ∈ Finset.Icc 1 k, (i : ℝ) * ε i) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)

/-- Lower bound `-‖yStar‖ * ε k ≤ inner ℝ C (X k - XStar)` for `k ≥ 1`. -/
theorem ipgm_neg_norm_mul_eps_le_inner_cost_sub
    {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C XStar : Matrix.SymmFrobenius n} {yStar : Y} {SStar : Matrix.SymmFrobenius n}
    {σ ε : ℕ → ℝ} {X : ℕ → Matrix.SymmFrobenius n} {y : ℕ → Y}
    {S : ℕ → Matrix.SymmFrobenius n}
    (hseq : IsIpgmSeq A b C σ ε X y S)
    (hKKT : IsSdpKKT A b C XStar yStar SStar) {k : ℕ} (hk : 1 ≤ k) :
    -‖yStar‖ * ε k ≤ inner ℝ C (X k - XStar) :=
  neg_norm_mul_le_inner_sub_of_approxPrimalFeasible (hseq.step hk).mem_approxPrimalFeasible hKKT

/-- Normalized lower bound `-(‖yStar‖ * k * ε k / k) ≤ inner ℝ C (X k - XStar)` for `k ≥ 1`. -/
theorem ipgm_neg_norm_mul_le_inner_cost_sub
    {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C XStar : Matrix.SymmFrobenius n} {yStar : Y} {SStar : Matrix.SymmFrobenius n}
    {σ ε : ℕ → ℝ} {X : ℕ → Matrix.SymmFrobenius n} {y : ℕ → Y}
    {S : ℕ → Matrix.SymmFrobenius n}
    (hseq : IsIpgmSeq A b C σ ε X y S)
    (hKKT : IsSdpKKT A b C XStar yStar SStar) {k : ℕ} (hk : 1 ≤ k) :
    -(‖yStar‖ * (k : ℝ) * ε k / (k : ℝ)) ≤ inner ℝ C (X k - XStar) := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have heq : -(‖yStar‖ * (k : ℝ) * ε k / (k : ℝ)) = -‖yStar‖ * ε k := by field_simp [hk_ne]
  rw [heq]
  exact ipgm_neg_norm_mul_eps_le_inner_cost_sub hseq hKKT hk

/-- Primal feasibility `O(1 / k)` bound: for every `k ≥ 1`, `‖A (X k) - b‖ ≤ ε k` and
`ε k ≤ (∑' i, (i : ℝ) * ε i) / k`. -/
theorem ipgm_primal_residual_le
    {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y} {C : Matrix.SymmFrobenius n}
    {σ ε : ℕ → ℝ} {X : ℕ → Matrix.SymmFrobenius n} {y : ℕ → Y}
    {S : ℕ → Matrix.SymmFrobenius n}
    (hseq : IsIpgmSeq A b C σ ε X y S) {k : ℕ} (hk : 1 ≤ k) :
    ‖A (X k) - b‖ ≤ ε k ∧ ε k ≤ (∑' i : ℕ, (i : ℝ) * ε i) / (k : ℝ) := by
  refine ⟨(hseq.step hk).primal_residual_le, ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ hk_pos, mul_comm]
  exact hseq.summable_mul_eps.le_tsum k fun i _ ↦
    mul_nonneg (Nat.cast_nonneg i) (hseq.eps_nonneg i)

/-- Explicit `O(1 / k)` bound on the absolute objective gap `|inner ℝ C (X k - XStar)|` for
`k ≥ 1`. -/
theorem ipgm_abs_inner_cost_sub_le
    {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C XStar : Matrix.SymmFrobenius n} {yStar : Y} {SStar : Matrix.SymmFrobenius n}
    {σ ε : ℕ → ℝ} {X : ℕ → Matrix.SymmFrobenius n} {y : ℕ → Y}
    {S : ℕ → Matrix.SymmFrobenius n} {M : ℝ}
    (hseq : IsIpgmSeq A b C σ ε X y S)
    (hKKT : IsSdpKKT A b C XStar yStar SStar)
    (hM : ∀ k, ‖y k‖ ≤ M) {k : ℕ} (hk : 1 ≤ k) :
    |inner ℝ C (X k - XStar)| ≤
      ((1 / (2 * σ 0)) * ‖X 0 - XStar‖ ^ 2 +
        (2 * M + ‖yStar‖) * ∑' i : ℕ, (i : ℝ) * ε i) / (k : ℝ) := by
  set Sε : ℝ := ∑' i : ℕ, (i : ℝ) * ε i
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM0 : 0 ≤ M := (norm_nonneg (y 0)).trans (hM 0)
  have hSε0 : 0 ≤ Sε := hseq.tsum_mul_eps_nonneg
  have hsum_le : ∑ i ∈ Finset.Icc 1 k, (i : ℝ) * ε i ≤ Sε :=
    hseq.summable_mul_eps.sum_le_tsum (Finset.Icc 1 k) fun i _ ↦
      mul_nonneg (Nat.cast_nonneg i) (hseq.eps_nonneg i)
  have hup := ipgm_inner_cost_sub_le hseq hKKT hM hk
  have hlo := ipgm_neg_norm_mul_eps_le_inner_cost_sub hseq hKKT hk
  have hεk := (ipgm_primal_residual_le hseq hk).2
  have hquad0 : 0 ≤ (1 / (2 * σ 0)) * ‖X 0 - XStar‖ ^ 2 := by have := hseq.2.2.1; positivity
  rw [abs_le]
  constructor
  · have h1 : -(‖yStar‖ * Sε / (k : ℝ)) ≤ -‖yStar‖ * ε k := by
      have hm := mul_le_mul_of_nonneg_left hεk (norm_nonneg yStar)
      rw [← mul_div_assoc] at hm
      linarith
    have h2 : ‖yStar‖ * Sε / (k : ℝ) ≤
        ((1 / (2 * σ 0)) * ‖X 0 - XStar‖ ^ 2 + (2 * M + ‖yStar‖) * Sε) / (k : ℝ) :=
      div_le_div_of_nonneg_right (by nlinarith) hk_pos.le
    linarith
  · calc inner ℝ C (X k - XStar)
        ≤ ((1 / (2 * σ 0)) * ‖X 0 - XStar‖ ^ 2 + 2 * M * ∑ i ∈ Finset.Icc 1 k, (i : ℝ) * ε i) /
            (k : ℝ) := by rw [one_div_mul_eq_div] at hup; exact hup
      _ ≤ ((1 / (2 * σ 0)) * ‖X 0 - XStar‖ ^ 2 + (2 * M + ‖yStar‖) * Sε) / (k : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hk_pos.le
          have : 0 ≤ ‖yStar‖ * Sε := mul_nonneg (norm_nonneg yStar) hSε0
          nlinarith

/-- Objective-value convergence `inner ℝ C (X k) → inner ℝ C XStar` for an iPGM sequence with
bounded dual iterates. -/
theorem ipgm_tendsto_inner_cost
    {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C XStar : Matrix.SymmFrobenius n} {yStar : Y} {SStar : Matrix.SymmFrobenius n}
    {σ ε : ℕ → ℝ} {X : ℕ → Matrix.SymmFrobenius n} {y : ℕ → Y}
    {S : ℕ → Matrix.SymmFrobenius n} {M : ℝ}
    (hseq : IsIpgmSeq A b C σ ε X y S)
    (hKKT : IsSdpKKT A b C XStar yStar SStar)
    (hM : ∀ k, ‖y k‖ ≤ M) :
    Filter.Tendsto (fun k ↦ inner ℝ C (X k)) Filter.atTop (nhds (inner ℝ C XStar)) := by
  rw [← tendsto_sub_nhds_zero_iff]
  set D : ℝ := (1 / (2 * σ 0)) * ‖X 0 - XStar‖ ^ 2 +
    (2 * M + ‖yStar‖) * ∑' i : ℕ, (i : ℝ) * ε i
  refine squeeze_zero_norm' (a := fun k : ℕ ↦ D / (k : ℝ)) ?_
    (tendsto_const_div_atTop_nhds_zero_nat D)
  refine Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩
  rw [← inner_sub_right, Real.norm_eq_abs]
  exact ipgm_abs_inner_cost_sub_le hseq hKKT hM hk

/-- Explicit dual infeasibility bound for all `k ≥ 2`. -/
theorem ipgm_dual_residual_explicit_bound_of_two_le
    {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C XStar : Matrix.SymmFrobenius n} {yStar : Y} {SStar : Matrix.SymmFrobenius n}
    {σ ε : ℕ → ℝ} {X : ℕ → Matrix.SymmFrobenius n} {y : ℕ → Y}
    {S : ℕ → Matrix.SymmFrobenius n} {M : ℝ}
    (hseq : IsIpgmSeq A b C σ ε X y S)
    (hKKT : IsSdpKKT A b C XStar yStar SStar)
    (hM : ∀ k, ‖y k‖ ≤ M) {k : ℕ} (hk : 2 ≤ k) :
    ‖A.adjoint (y k) + S k - C‖ ≤
      (1 / Real.sqrt (σ k)) *
        Real.sqrt ((1 / ((k - 1 : ℕ) : ℝ)) *
            ((1 / (2 * σ 0)) * ‖X 0 - XStar‖ ^ 2 +
              2 * M * ∑ i ∈ Finset.Icc 1 (k - 1), (i : ℝ) * ε i) +
          ‖yStar‖ * ε k + M * (ε (k - 1) + ε k)) := by
  have hk1 : 1 ≤ k := by omega
  have hkm1 : 1 ≤ k - 1 := by omega
  have hσk : 0 < σ k := hseq.sigma_pos k
  have hM0 : 0 ≤ M := (norm_nonneg (y 0)).trans (hM 0)
  have hdesc := ipgm_descent_step (hseq.step hk1) (hseq.mem_psdCone_primal (k - 1))
  have hCdiff : inner ℝ C (X (k - 1) - X k) =
      inner ℝ C (X (k - 1) - XStar) - inner ℝ C (X k - XStar) := by
    rw [show X (k - 1) - X k = (X (k - 1) - XStar) - (X k - XStar) by abel, inner_sub_right]
  have hy_bound :
      -inner ℝ (A.adjoint (y k)) (X (k - 1) - X k) ≤ M * (ε (k - 1) + ε k) := by
    have hadj : -inner ℝ (A.adjoint (y k)) (X (k - 1) - X k) =
        inner ℝ (y k) ((A (X k) - b) - (A (X (k - 1)) - b)) := by
      rw [ContinuousLinearMap.adjoint_inner_left, map_sub, ← inner_neg_right,
        show -(A (X (k - 1)) - A (X k)) = (A (X k) - b) - (A (X (k - 1)) - b) by abel]
    rw [hadj]
    have hcs := (abs_le.mp (abs_real_inner_le_norm (y k)
      ((A (X k) - b) - (A (X (k - 1)) - b)))).2
    have htri : ‖(A (X k) - b) - (A (X (k - 1)) - b)‖ ≤ ε (k - 1) + ε k := by
      have h1 := (hseq.step hkm1).primal_residual_le
      have h2 := (hseq.step hk1).primal_residual_le
      linarith [norm_sub_le (A (X k) - b) (A (X (k - 1)) - b)]
    calc inner ℝ (y k) ((A (X k) - b) - (A (X (k - 1)) - b))
        ≤ ‖y k‖ * ‖(A (X k) - b) - (A (X (k - 1)) - b)‖ := hcs
      _ ≤ M * (ε (k - 1) + ε k) := mul_le_mul (hM k) htri (norm_nonneg _) hM0
  have hup := ipgm_inner_cost_sub_le hseq hKKT hM hkm1
  have hlo := ipgm_neg_norm_mul_eps_le_inner_cost_sub hseq hKKT hk1
  set RHS : ℝ :=
    (1 / ((k - 1 : ℕ) : ℝ)) *
        ((1 / (2 * σ 0)) * ‖X 0 - XStar‖ ^ 2 +
          2 * M * ∑ i ∈ Finset.Icc 1 (k - 1), (i : ℝ) * ε i) +
      ‖yStar‖ * ε k + M * (ε (k - 1) + ε k)
  have hquad_le : (1 / σ k) * ‖X k - X (k - 1)‖ ^ 2 ≤ RHS := by dsimp only [RHS]; linarith
  have hsq_le : ‖A.adjoint (y k) + S k - C‖ ^ 2 ≤ (1 / σ k) * RHS := by
    rw [(hseq.step hk1).norm_dual_residual hσk]
    have hmul := mul_le_mul_of_nonneg_left hquad_le (show 0 ≤ 1 / σ k by positivity)
    calc ((1 / σ k) * ‖X k - X (k - 1)‖) ^ 2
        = (1 / σ k) * ((1 / σ k) * ‖X k - X (k - 1)‖ ^ 2) := by ring
      _ ≤ (1 / σ k) * RHS := hmul
  calc ‖A.adjoint (y k) + S k - C‖
      = Real.sqrt (‖A.adjoint (y k) + S k - C‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt ((1 / σ k) * RHS) := Real.sqrt_le_sqrt hsq_le
    _ = Real.sqrt (1 / σ k) * Real.sqrt RHS := Real.sqrt_mul (by positivity) RHS
    _ = (1 / Real.sqrt (σ k)) * Real.sqrt RHS := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]

/-- Global `O(1 / √(k σ k))` dual infeasibility bound for all `k ≥ 1`. -/
theorem ipgm_dual_residual_O_inv_sqrt_mul
    {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C XStar : Matrix.SymmFrobenius n} {yStar : Y} {SStar : Matrix.SymmFrobenius n}
    {σ ε : ℕ → ℝ} {X : ℕ → Matrix.SymmFrobenius n} {y : ℕ → Y}
    {S : ℕ → Matrix.SymmFrobenius n} {M : ℝ}
    (hseq : IsIpgmSeq A b C σ ε X y S)
    (hKKT : IsSdpKKT A b C XStar yStar SStar)
    (hM : ∀ k, ‖y k‖ ≤ M) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k : ℕ, 1 ≤ k →
      ‖A.adjoint (y k) + S k - C‖ ≤ D / Real.sqrt ((k : ℝ) * σ k) := by
  set Sε : ℝ := ∑' i : ℕ, (i : ℝ) * ε i
  have hM0 : 0 ≤ M := (norm_nonneg (y 0)).trans (hM 0)
  have hSε0 : 0 ≤ Sε := hseq.tsum_mul_eps_nonneg
  have hσ0 : 0 < σ 0 := hseq.2.2.1
  set B₂ : ℝ := (1 / σ 0) * ‖X 0 - XStar‖ ^ 2 + (7 * M + ‖yStar‖) * Sε
  have hB₂_nonneg : 0 ≤ B₂ := by positivity
  set D : ℝ := max (Real.sqrt B₂) (‖A.adjoint (y 1) + S 1 - C‖ * Real.sqrt (σ 1))
  refine ⟨D, le_max_of_le_left (Real.sqrt_nonneg B₂), fun k hk ↦ ?_⟩
  by_cases hk1 : k = 1
  · subst hk1
    have hsqrt1 : 0 < Real.sqrt (σ 1) := Real.sqrt_pos.mpr (hseq.sigma_pos 1)
    simp only [Nat.cast_one, one_mul]
    rw [le_div_iff₀ hsqrt1]
    exact le_max_right _ _
  · have hk2 : 2 ≤ k := by omega
    have hkm1 : 1 ≤ k - 1 := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hinv_km1 : 1 / ((k - 1 : ℕ) : ℝ) ≤ 2 / (k : ℝ) := by
      rw [div_le_div_iff₀ hkm1_pos hk_pos]
      have hcast : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by
        exact_mod_cast (show k ≤ 2 * (k - 1) by omega)
      linarith
    have hsum_le : ∑ i ∈ Finset.Icc 1 (k - 1), (i : ℝ) * ε i ≤ Sε :=
      hseq.summable_mul_eps.sum_le_tsum (Finset.Icc 1 (k - 1)) fun i _ ↦
        mul_nonneg (Nat.cast_nonneg i) (hseq.eps_nonneg i)
    have hεk : ε k ≤ Sε / (k : ℝ) := (ipgm_primal_residual_le hseq hk).2
    have hεkm1 : ε (k - 1) ≤ 2 * Sε / (k : ℝ) := by
      calc ε (k - 1) ≤ Sε / ((k - 1 : ℕ) : ℝ) := (ipgm_primal_residual_le hseq hkm1).2
        _ = Sε * (1 / ((k - 1 : ℕ) : ℝ)) := by ring
        _ ≤ Sε * (2 / (k : ℝ)) := mul_le_mul_of_nonneg_left hinv_km1 hSε0
        _ = 2 * Sε / (k : ℝ) := by ring
    have hinside :
        (1 / ((k - 1 : ℕ) : ℝ)) *
            ((1 / (2 * σ 0)) * ‖X 0 - XStar‖ ^ 2 +
              2 * M * ∑ i ∈ Finset.Icc 1 (k - 1), (i : ℝ) * ε i) +
          ‖yStar‖ * ε k + M * (ε (k - 1) + ε k) ≤ B₂ / (k : ℝ) := by
      have hquad_nonneg : 0 ≤ (1 / (2 * σ 0)) * ‖X 0 - XStar‖ ^ 2 + 2 * M * Sε := by positivity
      have hterm1 :
          (1 / ((k - 1 : ℕ) : ℝ)) *
              ((1 / (2 * σ 0)) * ‖X 0 - XStar‖ ^ 2 +
                2 * M * ∑ i ∈ Finset.Icc 1 (k - 1), (i : ℝ) * ε i) ≤
            (2 / (k : ℝ)) * ((1 / (2 * σ 0)) * ‖X 0 - XStar‖ ^ 2 + 2 * M * Sε) :=
        (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)).trans
          (mul_le_mul_of_nonneg_right hinv_km1 hquad_nonneg)
      have hterm2 : ‖yStar‖ * ε k ≤ ‖yStar‖ * (Sε / (k : ℝ)) :=
        mul_le_mul_of_nonneg_left hεk (norm_nonneg yStar)
      have hterm3 : M * (ε (k - 1) + ε k) ≤ M * (2 * Sε / (k : ℝ) + Sε / (k : ℝ)) :=
        mul_le_mul_of_nonneg_left (add_le_add hεkm1 hεk) hM0
      have hring :
          (2 / (k : ℝ)) * ((1 / (2 * σ 0)) * ‖X 0 - XStar‖ ^ 2 + 2 * M * Sε) +
            ‖yStar‖ * (Sε / (k : ℝ)) + M * (2 * Sε / (k : ℝ) + Sε / (k : ℝ)) =
            B₂ / (k : ℝ) := by dsimp only [B₂]; ring
      linarith
    have hexpl := ipgm_dual_residual_explicit_bound_of_two_le hseq hKKT hM hk2
    have hsqrt_le :
        (1 / Real.sqrt (σ k)) * Real.sqrt (B₂ / (k : ℝ)) =
          Real.sqrt B₂ / Real.sqrt ((k : ℝ) * σ k) := by
      rw [Real.sqrt_div hB₂_nonneg, Real.sqrt_mul hk_pos.le]
      ring
    calc ‖A.adjoint (y k) + S k - C‖
        ≤ (1 / Real.sqrt (σ k)) * Real.sqrt (B₂ / (k : ℝ)) :=
          hexpl.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hinside) (by positivity))
      _ = Real.sqrt B₂ / Real.sqrt ((k : ℝ) * σ k) := hsqrt_le
      _ ≤ D / Real.sqrt ((k : ℝ) * σ k) :=
          div_le_div_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)

/-- Combined non-asymptotic global convergence theorem for the inexact projected gradient method:
under bounded dual iterates `‖y k‖ ≤ M`, every iterate `k ≥ 1` satisfies the two-sided objective
gap bound, the `O(1 / k)` primal infeasibility bound, and the `O(1 / √(k σ k))` dual infeasibility
bound. -/
theorem thm_iPGM
    {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C XStar : Matrix.SymmFrobenius n} {yStar : Y} {SStar : Matrix.SymmFrobenius n}
    {σ ε : ℕ → ℝ} {X : ℕ → Matrix.SymmFrobenius n} {y : ℕ → Y}
    {S : ℕ → Matrix.SymmFrobenius n} {M : ℝ}
    (hseq : IsIpgmSeq A b C σ ε X y S)
    (hKKT : IsSdpKKT A b C XStar yStar SStar)
    (hM : ∀ k, ‖y k‖ ≤ M) :
    (∀ k : ℕ, 1 ≤ k →
      -(‖yStar‖ * (k : ℝ) * ε k / (k : ℝ)) ≤ inner ℝ C (X k - XStar) ∧
        inner ℝ C (X k - XStar) ≤
          (1 / (k : ℝ)) * ((1 / (2 * σ 0)) * ‖X 0 - XStar‖ ^ 2 +
            2 * M * ∑ i ∈ Finset.Icc 1 k, (i : ℝ) * ε i)) ∧
      (∀ k : ℕ, 1 ≤ k →
        ‖A (X k) - b‖ ≤ ε k ∧ ε k ≤ (∑' i : ℕ, (i : ℝ) * ε i) / (k : ℝ)) ∧
      (∃ D : ℝ, 0 ≤ D ∧ ∀ k : ℕ, 1 ≤ k →
        ‖A.adjoint (y k) + S k - C‖ ≤ D / Real.sqrt ((k : ℝ) * σ k)) :=
  ⟨fun _ hk ↦ ⟨ipgm_neg_norm_mul_le_inner_cost_sub hseq hKKT hk,
      ipgm_inner_cost_sub_le hseq hKKT hM hk⟩,
    fun _ hk ↦ ipgm_primal_residual_le hseq hk,
    ipgm_dual_residual_O_inv_sqrt_mul hseq hKKT hM⟩

/-! ### Step-size rate corollaries -/

/-- Under linear step-size growth `c * k ≤ σ k` (`c > 0`), the maximum of the objective gap,
primal residual, and dual residual decays at rate `O(1 / k)`. -/
theorem thm_iPGM_linear_stepsize_O_inv_k
    {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C XStar : Matrix.SymmFrobenius n} {yStar : Y} {SStar : Matrix.SymmFrobenius n}
    {σ ε : ℕ → ℝ} {X : ℕ → Matrix.SymmFrobenius n} {y : ℕ → Y}
    {S : ℕ → Matrix.SymmFrobenius n} {M : ℝ}
    (hseq : IsIpgmSeq A b C σ ε X y S)
    (hKKT : IsSdpKKT A b C XStar yStar SStar)
    (hM : ∀ k, ‖y k‖ ≤ M)
    (hσ : ∃ c > 0, ∀ k : ℕ, 1 ≤ k → c * (k : ℝ) ≤ σ k) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k : ℕ, 1 ≤ k →
      max |inner ℝ C (X k - XStar)|
        (max ‖A (X k) - b‖ ‖A.adjoint (y k) + S k - C‖) ≤ D / (k : ℝ) := by
  obtain ⟨c, hc, hσ_ge⟩ := hσ
  obtain ⟨D₃, hD₃_nonneg, hD₃⟩ := ipgm_dual_residual_O_inv_sqrt_mul hseq hKKT hM
  set Sε : ℝ := ∑' i : ℕ, (i : ℝ) * ε i
  set D₁ : ℝ := (1 / (2 * σ 0)) * ‖X 0 - XStar‖ ^ 2 + (2 * M + ‖yStar‖) * Sε
  set D : ℝ := max D₁ (max Sε (D₃ / Real.sqrt c))
  refine ⟨D, le_max_of_le_right (le_max_of_le_left hseq.tsum_mul_eps_nonneg), fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  refine max_le ?_ (max_le ?_ ?_)
  · exact (ipgm_abs_inner_cost_sub_le hseq hKKT hM hk).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) hk_pos.le)
  · have hpr := ipgm_primal_residual_le hseq hk
    exact (hpr.1.trans hpr.2).trans
      (div_le_div_of_nonneg_right (le_max_of_le_right (le_max_left _ _)) hk_pos.le)
  · have hmul : Real.sqrt c * (k : ℝ) ≤ Real.sqrt ((k : ℝ) * σ k) := by
      have hsq : c * (k : ℝ) ^ 2 ≤ (k : ℝ) * σ k := by
        have := mul_le_mul_of_nonneg_left (hσ_ge k hk) hk_pos.le
        linarith
      calc Real.sqrt c * (k : ℝ)
          = Real.sqrt c * Real.sqrt ((k : ℝ) ^ 2) := by rw [Real.sqrt_sq hk_pos.le]
        _ = Real.sqrt (c * (k : ℝ) ^ 2) := (Real.sqrt_mul hc.le _).symm
        _ ≤ Real.sqrt ((k : ℝ) * σ k) := Real.sqrt_le_sqrt hsq
    calc ‖A.adjoint (y k) + S k - C‖
        ≤ D₃ / Real.sqrt ((k : ℝ) * σ k) := hD₃ k hk
      _ ≤ D₃ / (Real.sqrt c * (k : ℝ)) :=
          div_le_div_of_nonneg_left hD₃_nonneg (mul_pos (Real.sqrt_pos.mpr hc) hk_pos) hmul
      _ = (D₃ / Real.sqrt c) / (k : ℝ) := by rw [div_div]
      _ ≤ D / (k : ℝ) :=
          div_le_div_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) hk_pos.le

/-- Under square-root step-size growth `c * √k ≤ σ k` (`c > 0`), the objective gap and primal
residual decay at rate `O(1 / k)` while the dual residual decays at rate `O(k^{-3/4})`. -/
theorem thm_iPGM_sqrt_stepsize_rates
    {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C XStar : Matrix.SymmFrobenius n} {yStar : Y} {SStar : Matrix.SymmFrobenius n}
    {σ ε : ℕ → ℝ} {X : ℕ → Matrix.SymmFrobenius n} {y : ℕ → Y}
    {S : ℕ → Matrix.SymmFrobenius n} {M : ℝ}
    (hseq : IsIpgmSeq A b C σ ε X y S)
    (hKKT : IsSdpKKT A b C XStar yStar SStar)
    (hM : ∀ k, ‖y k‖ ≤ M)
    (hσ : ∃ c > 0, ∀ k : ℕ, 1 ≤ k → c * Real.sqrt (k : ℝ) ≤ σ k) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k : ℕ, 1 ≤ k →
      |inner ℝ C (X k - XStar)| ≤ D / (k : ℝ) ∧
        ‖A (X k) - b‖ ≤ D / (k : ℝ) ∧
        ‖A.adjoint (y k) + S k - C‖ ≤ D / ((k : ℝ) ^ (3 / 4 : ℝ)) := by
  obtain ⟨c, hc, hσ_ge⟩ := hσ
  obtain ⟨D₃, hD₃_nonneg, hD₃⟩ := ipgm_dual_residual_O_inv_sqrt_mul hseq hKKT hM
  set Sε : ℝ := ∑' i : ℕ, (i : ℝ) * ε i
  set D₁ : ℝ := (1 / (2 * σ 0)) * ‖X 0 - XStar‖ ^ 2 + (2 * M + ‖yStar‖) * Sε
  set D : ℝ := max D₁ (max Sε (D₃ / Real.sqrt c))
  refine ⟨D, le_max_of_le_right (le_max_of_le_left hseq.tsum_mul_eps_nonneg), fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrpow_eq : Real.sqrt ((k : ℝ) * Real.sqrt (k : ℝ)) = (k : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]
    have hmul : (k : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) = (k : ℝ) ^ (1 + 1 / 2 : ℝ) := by
      rw [Real.rpow_add hk_pos, Real.rpow_one]
    rw [hmul, ← Real.rpow_mul hk_pos.le]
    norm_num
  have hsqrt_le : Real.sqrt c * ((k : ℝ) ^ (3 / 4 : ℝ)) ≤ Real.sqrt ((k : ℝ) * σ k) := by
    rw [← hrpow_eq, ← Real.sqrt_mul hc.le]
    refine Real.sqrt_le_sqrt ?_
    have := mul_le_mul_of_nonneg_left (hσ_ge k hk) hk_pos.le
    linarith
  have hrpow_pos : 0 < (k : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_pos_of_pos hk_pos _
  refine ⟨?_, ?_, ?_⟩
  · exact (ipgm_abs_inner_cost_sub_le hseq hKKT hM hk).trans
      (div_le_div_of_nonneg_right (le_max_left _ _) hk_pos.le)
  · have hpr := ipgm_primal_residual_le hseq hk
    exact (hpr.1.trans hpr.2).trans
      (div_le_div_of_nonneg_right (le_max_of_le_right (le_max_left _ _)) hk_pos.le)
  · calc ‖A.adjoint (y k) + S k - C‖
        ≤ D₃ / Real.sqrt ((k : ℝ) * σ k) := hD₃ k hk
      _ ≤ D₃ / (Real.sqrt c * ((k : ℝ) ^ (3 / 4 : ℝ))) :=
          div_le_div_of_nonneg_left hD₃_nonneg (mul_pos (Real.sqrt_pos.mpr hc) hrpow_pos) hsqrt_le
      _ = (D₃ / Real.sqrt c) / ((k : ℝ) ^ (3 / 4 : ℝ)) := by rw [div_div]
      _ ≤ D / ((k : ℝ) ^ (3 / 4 : ℝ)) :=
          div_le_div_of_nonneg_right (le_max_of_le_right (le_max_right _ _)) hrpow_pos.le

private lemma half_mul_sqrt_le_sum_sqrt :
    ∀ k : ℕ, (1 / 2 : ℝ) * (k : ℝ) * Real.sqrt (k : ℝ) ≤
      ∑ j ∈ Finset.Icc 1 k, Real.sqrt (j : ℝ)
  | 0 => by simp
  | k + 1 => by
    have ih := half_mul_sqrt_le_sum_sqrt k
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hstep :
        (1 / 2 : ℝ) * ((k + 1 : ℕ) : ℝ) * Real.sqrt ((k + 1 : ℕ) : ℝ) ≤
          (1 / 2 : ℝ) * (k : ℝ) * Real.sqrt (k : ℝ) + Real.sqrt ((k + 1 : ℕ) : ℝ) := by
      cases k with
      | zero => simp; norm_num
      | succ m =>
        have hm : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        have hsq : (((m + 1 : ℕ) : ℝ) - 1) * Real.sqrt ((m + 2 : ℕ) : ℝ) ≤
            ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) := by
          have h2 : 0 ≤ ((m + 1 : ℕ) : ℝ) * Real.sqrt ((m + 1 : ℕ) : ℝ) :=
            mul_nonneg (by positivity) (Real.sqrt_nonneg _)
          refine le_of_sq_le_sq ?_ h2
          rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]
          push_cast
          nlinarith
        have hcast : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        have hcast2 : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        rw [hcast2] at hsq
        linarith
    linarith

/-- Under square-root step-size growth `c * √k ≤ σ k` (`c > 0`) and exact projections
(`∀ k ≥ 1, ε k = 0`), weighting by `∑_{j=1}^k σ j` yields `O(k^{-3/2})` objective decay and
`O(1 / k)` convergence for the maximum of all three KKT residuals. -/
theorem thm_iPGM_sqrt_stepsize_exact_O_inv_k
    {A : Matrix.SymmFrobenius n →L[ℝ] Y} {b : Y}
    {C XStar : Matrix.SymmFrobenius n} {yStar : Y} {SStar : Matrix.SymmFrobenius n}
    {σ ε : ℕ → ℝ} {X : ℕ → Matrix.SymmFrobenius n} {y : ℕ → Y}
    {S : ℕ → Matrix.SymmFrobenius n}
    (hseq : IsIpgmSeq A b C σ ε X y S)
    (hKKT : IsSdpKKT A b C XStar yStar SStar)
    (hσ : ∃ c > 0, ∀ k : ℕ, 1 ≤ k → c * Real.sqrt (k : ℝ) ≤ σ k)
    (hexact : ∀ k : ℕ, 1 ≤ k → ε k = 0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ k : ℕ, 1 ≤ k →
      max |inner ℝ C (X k - XStar)|
        (max ‖A (X k) - b‖ ‖A.adjoint (y k) + S k - C‖) ≤ D / (k : ℝ) := by
  obtain ⟨c, hc, hσ_ge⟩ := hσ
  have hAX : ∀ k, 1 ≤ k → A (X k) = b := fun k hk ↦ by
    have hle := (hseq.step hk).primal_residual_le
    rw [hexact k hk] at hle
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hle)
  have hgap_nonneg : ∀ k, 1 ≤ k → 0 ≤ inner ℝ C (X k - XStar) := fun k hk ↦ by
    have hlo := ipgm_neg_norm_mul_eps_le_inner_cost_sub hseq hKKT hk
    rw [hexact k hk, mul_zero] at hlo
    exact hlo
  have hdesc_exact : ∀ k, 2 ≤ k →
      (1 / σ k) * ‖X k - X (k - 1)‖ ^ 2 ≤
        inner ℝ C (X (k - 1) - XStar) - inner ℝ C (X k - XStar) := fun k hk ↦ by
    have h := ipgm_descent_step (hseq.step (by omega)) (hseq.mem_psdCone_primal (k - 1))
    have hadj : inner ℝ (A.adjoint (y k)) (X (k - 1) - X k) = 0 := by
      rw [ContinuousLinearMap.adjoint_inner_left, map_sub, hAX (k - 1) (by omega),
        hAX k (by omega), sub_self, inner_zero_right]
    have hC : inner ℝ C (X (k - 1) - X k) =
        inner ℝ C (X (k - 1) - XStar) - inner ℝ C (X k - XStar) := by
      rw [show X (k - 1) - X k = (X (k - 1) - XStar) - (X k - XStar) by abel, inner_sub_right]
    linarith
  have hgap_anti : ∀ i j, 1 ≤ i → i ≤ j →
      inner ℝ C (X j - XStar) ≤ inner ℝ C (X i - XStar) := by
    intro i j hi hij
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
    induction d with
    | zero => simp
    | succ d ih =>
      have hstep := hdesc_exact (i + d + 1) (by omega)
      have hnonneg : 0 ≤ (1 / σ (i + d + 1)) * ‖X (i + d + 1) - X (i + d)‖ ^ 2 := by
        have := hseq.sigma_pos (i + d + 1); positivity
      simp only [Nat.add_sub_cancel] at hstep
      rw [← Nat.add_assoc]
      linarith [ih (Nat.le_add_right i d)]
  have hstep_energy : ∀ j, 1 ≤ j →
      σ j * inner ℝ C (X j - XStar) ≤
        (1 / 2) * ‖X (j - 1) - XStar‖ ^ 2 - (1 / 2) * ‖X j - XStar‖ ^ 2 := by
    intro j hj
    have hopt := ipgm_opt_step (hseq.step hj) hKKT.2.2.2.1
    have hadj : inner ℝ (A.adjoint (y j)) (X j - XStar) = 0 := by
      rw [ContinuousLinearMap.adjoint_inner_left, map_sub, hAX j hj, hKKT.1,
        sub_self, inner_zero_right]
    have hC : inner ℝ C (XStar - X j) = -inner ℝ C (X j - XStar) := by
      rw [← neg_sub (X j) XStar, inner_neg_right]
    have hσj := hseq.sigma_pos j
    have hmul := mul_le_mul_of_nonneg_left (show (1 / σ j) * ‖X j - X (j - 1)‖ ^ 2 +
        (1 / σ j) * inner ℝ (X (j - 1) - XStar) (X j - X (j - 1)) ≤
        -inner ℝ C (X j - XStar) by linarith) hσj.le
    have hcancel :
        σ j * ((1 / σ j) * ‖X j - X (j - 1)‖ ^ 2 +
          (1 / σ j) * inner ℝ (X (j - 1) - XStar) (X j - X (j - 1))) =
          ‖X j - X (j - 1)‖ ^ 2 + inner ℝ (X (j - 1) - XStar) (X j - X (j - 1)) := by
      field_simp [hσj.ne']
    set ePrev : Matrix.SymmFrobenius n := X (j - 1) - XStar
    set ej : Matrix.SymmFrobenius n := X j - XStar
    have heDiff : X j - X (j - 1) = ej - ePrev := by dsimp only [ej, ePrev]; abel
    have hnsq := norm_sub_sq_real ej ePrev
    have hinner : inner ℝ ePrev (ej - ePrev) = inner ℝ ej ePrev - ‖ePrev‖ ^ 2 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
    rw [hcancel, heDiff, hinner] at hmul
    nlinarith [sq_nonneg ‖ej - ePrev‖]
  have hsum_energy : ∀ m : ℕ,
      ∑ j ∈ Finset.Icc 1 m, σ j * inner ℝ C (X j - XStar) ≤
        (1 / 2) * ‖X 0 - XStar‖ ^ 2 - (1 / 2) * ‖X m - XStar‖ ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ r ih =>
      have hIcc : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp)]
      have hs := hstep_energy (r + 1) (Nat.succ_pos r)
      simp only [Nat.add_sub_cancel] at hs
      linarith
  have hgap_bound : ∀ m, 1 ≤ m →
      inner ℝ C (X m - XStar) ≤
        (‖X 0 - XStar‖ ^ 2 / c) / ((m : ℝ) * Real.sqrt (m : ℝ)) := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hS_lower : (c / 2) * ((m : ℝ) * Real.sqrt (m : ℝ)) ≤
        ∑ j ∈ Finset.Icc 1 m, σ j := by
      calc (c / 2) * ((m : ℝ) * Real.sqrt (m : ℝ))
          = c * ((1 / 2 : ℝ) * (m : ℝ) * Real.sqrt (m : ℝ)) := by ring
        _ ≤ c * ∑ j ∈ Finset.Icc 1 m, Real.sqrt (j : ℝ) :=
            mul_le_mul_of_nonneg_left (half_mul_sqrt_le_sum_sqrt m) hc.le
        _ = ∑ j ∈ Finset.Icc 1 m, c * Real.sqrt (j : ℝ) := Finset.mul_sum _ _ _
        _ ≤ ∑ j ∈ Finset.Icc 1 m, σ j :=
            Finset.sum_le_sum fun j hj ↦ hσ_ge j (Finset.mem_Icc.mp hj).1
    have hprod_le :
        (∑ j ∈ Finset.Icc 1 m, σ j) * inner ℝ C (X m - XStar) ≤
          (1 / 2) * ‖X 0 - XStar‖ ^ 2 := by
      calc (∑ j ∈ Finset.Icc 1 m, σ j) * inner ℝ C (X m - XStar)
          = ∑ j ∈ Finset.Icc 1 m, σ j * inner ℝ C (X m - XStar) := Finset.sum_mul _ _ _
        _ ≤ ∑ j ∈ Finset.Icc 1 m, σ j * inner ℝ C (X j - XStar) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hj' := Finset.mem_Icc.mp hj
            exact mul_le_mul_of_nonneg_left (hgap_anti j m hj'.1 hj'.2) (hseq.sigma_pos j).le
        _ ≤ (1 / 2) * ‖X 0 - XStar‖ ^ 2 - (1 / 2) * ‖X m - XStar‖ ^ 2 := hsum_energy m
        _ ≤ (1 / 2) * ‖X 0 - XStar‖ ^ 2 := by nlinarith [sq_nonneg ‖X m - XStar‖]
    have hmul_le :
        (c / 2) * ((m : ℝ) * Real.sqrt (m : ℝ)) * inner ℝ C (X m - XStar) ≤
          (1 / 2) * ‖X 0 - XStar‖ ^ 2 :=
      (mul_le_mul_of_nonneg_right hS_lower (hgap_nonneg m hm)).trans hprod_le
    rw [le_div_iff₀ (mul_pos hm_pos (Real.sqrt_pos.mpr hm_pos)), le_div_iff₀ hc]
    linarith
  set D : ℝ := max (‖X 0 - XStar‖ ^ 2 / c)
    (max (2 * ‖X 0 - XStar‖ / c) ‖A.adjoint (y 1) + S 1 - C‖)
  refine ⟨D, le_max_of_le_right (le_max_of_le_right (norm_nonneg _)), fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  refine max_le ?_ (max_le ?_ ?_)
  · rw [abs_of_nonneg (hgap_nonneg k hk)]
    have hsqrt_ge_one : (1 : ℝ) ≤ Real.sqrt (k : ℝ) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (k : ℝ) := Real.sqrt_le_sqrt hk1
    have hkmul : (k : ℝ) ≤ (k : ℝ) * Real.sqrt (k : ℝ) :=
      le_mul_of_one_le_right hk_pos.le hsqrt_ge_one
    calc inner ℝ C (X k - XStar)
        ≤ (‖X 0 - XStar‖ ^ 2 / c) / ((k : ℝ) * Real.sqrt (k : ℝ)) := hgap_bound k hk
      _ ≤ (‖X 0 - XStar‖ ^ 2 / c) / (k : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hk_pos hkmul
      _ ≤ D / (k : ℝ) := div_le_div_of_nonneg_right (le_max_left _ _) hk_pos.le
  · rw [hAX k hk, sub_self, norm_zero]
    exact div_nonneg (le_max_of_le_right (le_max_of_le_right (norm_nonneg _))) hk_pos.le
  · by_cases hk1 : k = 1
    · subst hk1
      simp only [Nat.cast_one, div_one]
      exact le_max_of_le_right (le_max_right _ _)
    · have hk2 : 2 ≤ k := by omega
      have hkm1 : 1 ≤ k - 1 := by omega
      have hσk := hseq.sigma_pos k
      have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsq_dual :
          ‖A.adjoint (y k) + S k - C‖ ^ 2 ≤ ((2 * ‖X 0 - XStar‖ / c) / (k : ℝ)) ^ 2 := by
        rw [(hseq.step hk).norm_dual_residual hσk]
        have hstep_sq :
            ((1 / σ k) * ‖X k - X (k - 1)‖) ^ 2 ≤ (1 / σ k) * inner ℝ C (X (k - 1) - XStar) := by
          have hd := hdesc_exact k hk2
          have h1 : (1 / σ k) * ‖X k - X (k - 1)‖ ^ 2 ≤ inner ℝ C (X (k - 1) - XStar) := by
            linarith [hgap_nonneg k hk]
          calc ((1 / σ k) * ‖X k - X (k - 1)‖) ^ 2
              = (1 / σ k) * ((1 / σ k) * ‖X k - X (k - 1)‖ ^ 2) := by ring
            _ ≤ (1 / σ k) * inner ℝ C (X (k - 1) - XStar) :=
                mul_le_mul_of_nonneg_left h1 (by positivity)
        have hinv_σ : 1 / σ k ≤ 1 / (c * Real.sqrt (k : ℝ)) :=
          one_div_le_one_div_of_le (mul_pos hc (Real.sqrt_pos.mpr hk_pos)) (hσ_ge k hk)
        have hden_ge :
            ((k : ℝ) / 2) ^ 2 ≤
              Real.sqrt (k : ℝ) * (((k - 1 : ℕ) : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ)) := by
          have hkm1_le : Real.sqrt ((k - 1 : ℕ) : ℝ) ≤ Real.sqrt (k : ℝ) :=
            Real.sqrt_le_sqrt (Nat.cast_le.mpr (Nat.sub_le k 1))
          have hhalf : (k : ℝ) / 2 ≤ ((k - 1 : ℕ) : ℝ) := by
            have hcast : (k : ℝ) ≤ 2 * ((k - 1 : ℕ) : ℝ) := by
              exact_mod_cast (show k ≤ 2 * (k - 1) by omega)
            linarith
          have hsq1 : ((k : ℝ) / 2) ^ 2 ≤ ((k - 1 : ℕ) : ℝ) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hhalf 2
          have hsq2 : ((k - 1 : ℕ) : ℝ) ^ 2 =
              Real.sqrt ((k - 1 : ℕ) : ℝ) *
                (((k - 1 : ℕ) : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ)) := by
            have := Real.mul_self_sqrt hkm1_pos.le
            nlinarith
          have hsq3 :
              Real.sqrt ((k - 1 : ℕ) : ℝ) * (((k - 1 : ℕ) : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ)) ≤
                Real.sqrt (k : ℝ) * (((k - 1 : ℕ) : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right hkm1_le (by positivity)
          linarith
        calc ((1 / σ k) * ‖X k - X (k - 1)‖) ^ 2
            ≤ (1 / σ k) * inner ℝ C (X (k - 1) - XStar) := hstep_sq
          _ ≤ (1 / (c * Real.sqrt (k : ℝ))) *
                ((‖X 0 - XStar‖ ^ 2 / c) /
                  (((k - 1 : ℕ) : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ))) :=
              mul_le_mul hinv_σ (hgap_bound (k - 1) hkm1) (hgap_nonneg (k - 1) hkm1) (by positivity)
          _ = (‖X 0 - XStar‖ ^ 2 / c ^ 2) /
                (Real.sqrt (k : ℝ) * (((k - 1 : ℕ) : ℝ) * Real.sqrt ((k - 1 : ℕ) : ℝ))) := by
              ring
          _ ≤ (‖X 0 - XStar‖ ^ 2 / c ^ 2) / ((k : ℝ) / 2) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
          _ = ((2 * ‖X 0 - XStar‖ / c) / (k : ℝ)) ^ 2 := by ring
      exact (le_of_sq_le_sq hsq_dual (by positivity)).trans
        (div_le_div_of_nonneg_right (le_max_of_le_right (le_max_left _ _)) hk_pos.le)

/-- Rate sharpness verification: the bound `1 / √(k * √k) = k^{-3/4}` is not `O(1 / k)`. -/
theorem not_O_inv_k_of_inv_sqrt_mul_sqrt :
    ¬ ∃ D : ℝ, ∀ k : ℕ, 1 ≤ k → 1 / Real.sqrt ((k : ℝ) * Real.sqrt (k : ℝ)) ≤ D / (k : ℝ) := by
  rintro ⟨D, hD⟩
  obtain ⟨m, hm⟩ := exists_nat_gt (max D 1)
  have hm1 : 1 ≤ m := by
    have : (1 : ℝ) < (m : ℝ) := (le_max_right D 1).trans_lt hm
    exact_mod_cast this.le
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hspec := hD (m ^ 4) (one_le_pow₀ hm1)
  have hsqrt1 : Real.sqrt (((m ^ 4 : ℕ) : ℝ)) = (m : ℝ) ^ 2 := by
    rw [Nat.cast_pow, show (m : ℝ) ^ 4 = ((m : ℝ) ^ 2) ^ 2 by ring,
      Real.sqrt_sq (sq_nonneg (m : ℝ))]
  have hsqrt2 : Real.sqrt (((m ^ 4 : ℕ) : ℝ) * Real.sqrt (((m ^ 4 : ℕ) : ℝ))) = (m : ℝ) ^ 3 := by
    rw [hsqrt1, Nat.cast_pow, show (m : ℝ) ^ 4 * (m : ℝ) ^ 2 = ((m : ℝ) ^ 3) ^ 2 by ring,
      Real.sqrt_sq (pow_nonneg hm_pos.le 3)]
  rw [hsqrt2, Nat.cast_pow] at hspec
  have hmul := mul_le_mul_of_nonneg_right hspec (pow_nonneg hm_pos.le 4)
  have hlhs : 1 / (m : ℝ) ^ 3 * (m : ℝ) ^ 4 = (m : ℝ) := by field_simp [hm_pos.ne']
  have hrhs : D / (m : ℝ) ^ 4 * (m : ℝ) ^ 4 = D := by field_simp [hm_pos.ne']
  rw [hlhs, hrhs] at hmul
  linarith [(le_max_left D 1).trans_lt hm]

end IpgmConvergence

/-! ### Active `Fin 2` non-vacuity witness -/

section FinTwoIpgmWitness

private lemma norm_finOne_euclid (a : ℝ) : ‖(!₂[a] : EuclideanSpace ℝ (Fin 1))‖ = |a| := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq_eq_abs]

/-- Active `Fin 2` non-vacuity witness for iPGM on the trace-constrained SDP `(finTwoTraceFamily,
!₂[1], finTwoDiagCost)`: starting from the suboptimal primal-feasible midpoint
`X 0 = (1/2) • (E₀₀ + E₁₁) ≠ E₀₀`, with strictly increasing step sizes `σ k = k + 1` and strictly
positive inexactness tolerances `ε k = 1 / (k + 1)^3`, the sequence satisfies `IsIpgmSeq`,
`∀ k, ‖y k‖ ≤ 2`, genuine inexactness `∀ k ≥ 1, 0 < ‖A (X k) - b‖`, and `IsSdpKKT` at
`(E₀₀, !₂[1], E₁₁)`. -/
theorem finTwo_ipgm_witness :
    ∃ (σ ε : ℕ → ℝ) (X : ℕ → Matrix.SymmFrobenius (Fin 2))
      (y : ℕ → EuclideanSpace ℝ (Fin 1)) (S : ℕ → Matrix.SymmFrobenius (Fin 2)),
      IsIpgmSeq (sdpConstraintOp finTwoTraceFamily) (!₂[1] : EuclideanSpace ℝ (Fin 1))
        finTwoDiagCost σ ε X y S ∧
      (∀ k, ‖y k‖ ≤ 2) ∧
      IsSdpKKT (sdpConstraintOp finTwoTraceFamily) (!₂[1] : EuclideanSpace ℝ (Fin 1))
        finTwoDiagCost (Matrix.SymmFrobenius.symmSingle 0 0)
        (!₂[1] : EuclideanSpace ℝ (Fin 1)) (Matrix.SymmFrobenius.symmSingle 1 1) ∧
      X 0 ≠ Matrix.SymmFrobenius.symmSingle 0 0 ∧
      (∀ k, 1 ≤ k →
        0 < ‖sdpConstraintOp finTwoTraceFamily (X k) - (!₂[1] : EuclideanSpace ℝ (Fin 1))‖) := by
  let E₀ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 0 0
  let E₁ : Matrix.SymmFrobenius (Fin 2) := Matrix.SymmFrobenius.symmSingle 1 1
  let b : EuclideanSpace ℝ (Fin 1) := !₂[1]
  let A := sdpConstraintOp finTwoTraceFamily
  let σ : ℕ → ℝ := fun k ↦ (k : ℝ) + 1
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1) ^ 3
  let X : ℕ → Matrix.SymmFrobenius (Fin 2) := fun k ↦
    match k with
    | 0 => (1 / 2 : ℝ) • (E₀ + E₁)
    | _ + 1 => (1 + ε k) • E₀
  let μ : ℕ → ℝ := fun k ↦
    match k with
    | 0 => 1
    | 1 => 21 / 16
    | k' + 2 => 1 + (ε (k' + 2) - ε (k' + 1)) / σ (k' + 2)
  let y : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ !₂[μ k]
  let S : ℕ → Matrix.SymmFrobenius (Fin 2) := fun k ↦
    match k with
    | 0 => E₁
    | 1 => (7 / 16 : ℝ) • E₁
    | k' + 2 => (2 - μ (k' + 2)) • E₁
  have hE₀_psd : E₀ ∈ ProperCone.psdCone (Fin 2) := ProperCone.symmSingle_self_mem_psdCone 0
  have hE₁_psd : E₁ ∈ ProperCone.psdCone (Fin 2) := ProperCone.symmSingle_self_mem_psdCone 1
  have hinner01 : inner ℝ E₀ E₁ = 0 := by
    simp only [E₀, E₁, Matrix.SymmFrobenius.inner_symmSingle_self_left,
      Matrix.SymmFrobenius.toMatrix_symmSingle_apply]
    norm_num
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by dsimp only [ε]; positivity
  have hε_le_one : ∀ k, ε k ≤ 1 := fun k ↦ by
    dsimp only [ε]
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hε_anti : ∀ k, ε (k + 1) ≤ ε k := fun k ↦ by
    dsimp only [ε]
    exact one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (by push_cast; linarith) 3)
  have hAE₀ : ∀ t : ℝ, A (t • E₀) - b = !₂[t - 1] := fun t ↦ by
    ext i
    fin_cases i
    simp only [A, b, E₀, PiLp.sub_apply, sdpConstraintOp_ofLp_apply, finTwoTraceFamily_apply,
      inner_add_left, inner_smul_right, Matrix.SymmFrobenius.inner_symmSingle_self_left,
      Matrix.SymmFrobenius.toMatrix_symmSingle_apply, Fin.reduceEq, and_self, or_self, ↓reduceIte,
      add_zero, mul_one]
    rfl
  have hadj_y : ∀ t : ℝ, A.adjoint (!₂[t] : EuclideanSpace ℝ (Fin 1)) = t • (E₀ + E₁) := fun t ↦ by
    rw [adjoint_sdpConstraintOp, Fin.sum_univ_one, finTwoTraceFamily_apply]
    rfl
  have hsum : Summable (fun k : ℕ ↦ (k : ℝ) * ε k) := by
    have h2 : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
      have h := (summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) 1).mpr
        (Real.summable_one_div_nat_pow.mpr one_lt_two)
      convert h using 1
      ext k
      simp [Nat.cast_add, Nat.cast_one]
    refine Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (Nat.cast_nonneg k) (hε_pos k).le) (fun k ↦ ?_) h2
    dsimp only [ε]
    have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    calc (k : ℝ) * (1 / ((k : ℝ) + 1) ^ 3)
        ≤ ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1) ^ 3) :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 1 / ((k : ℝ) + 1) ^ 2 := by field_simp [hpos.ne']
  have hseq : IsIpgmSeq A b finTwoDiagCost σ ε X y S := by
    refine ⟨(ProperCone.psdCone (Fin 2)).smul_mem
        ((ProperCone.psdCone (Fin 2)).add_mem hE₀_psd hE₁_psd) (by norm_num),
      hE₁_psd, by dsimp only [σ]; norm_num,
      fun a b hab ↦ by dsimp only [σ]; linarith [Nat.cast_le (α := ℝ).mpr hab],
      fun k ↦ (hε_pos k).le, hsum, ?_⟩
    intro k hk
    match k with
    | 0 => omega
    | 1 =>
      have hε1 : ε 1 = 1 / 8 := by dsimp only [ε]; norm_num
      have hσ1 : σ 1 = 2 := by dsimp only [σ]; norm_num
      refine ⟨(ProperCone.psdCone (Fin 2)).smul_mem hE₀_psd (by linarith [hε_pos 1]),
        (ProperCone.psdCone (Fin 2)).smul_mem hE₁_psd (by norm_num), ?_, ?_, ?_⟩
      · change ‖A ((1 + ε 1) • E₀) - b‖ ≤ ε 1
        rw [hAE₀, add_sub_cancel_left, norm_finOne_euclid, abs_of_pos (hε_pos 1)]
      · change A.adjoint (!₂[21 / 16]) + (7 / 16 : ℝ) • E₁ - finTwoDiagCost -
            (1 / σ 1) • ((1 + ε 1) • E₀ - (1 / 2 : ℝ) • (E₀ + E₁)) = 0
        rw [hadj_y, finTwoDiagCost_def, hε1, hσ1]
        change (21 / 16 : ℝ) • (E₀ + E₁) + (7 / 16 : ℝ) • E₁ - (E₀ + (2 : ℝ) • E₁) -
            (1 / (2 : ℝ)) • ((1 + 1 / 8 : ℝ) • E₀ - (1 / 2 : ℝ) • (E₀ + E₁)) = 0
        module
      · change inner ℝ ((1 + ε 1) • E₀) ((7 / 16 : ℝ) • E₁) = 0
        rw [inner_smul_left, inner_smul_right, hinner01, mul_zero, mul_zero]
    | k' + 2 =>
      have hμ_le1 : μ (k' + 2) ≤ 1 := by
        dsimp only [μ]
        have hdiff : ε (k' + 2) - ε (k' + 1) ≤ 0 := sub_nonpos.mpr (hε_anti (k' + 1))
        have hdiv : (ε (k' + 2) - ε (k' + 1)) / σ (k' + 2) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg hdiff (by dsimp only [σ]; positivity)
        linarith
      refine ⟨(ProperCone.psdCone (Fin 2)).smul_mem hE₀_psd (by linarith [hε_pos (k' + 2)]),
        (ProperCone.psdCone (Fin 2)).smul_mem hE₁_psd (by linarith), ?_, ?_, ?_⟩
      · change ‖A ((1 + ε (k' + 2)) • E₀) - b‖ ≤ ε (k' + 2)
        rw [hAE₀, add_sub_cancel_left, norm_finOne_euclid, abs_of_pos (hε_pos (k' + 2))]
      · change A.adjoint (!₂[μ (k' + 2)]) + (2 - μ (k' + 2)) • E₁ - finTwoDiagCost -
            (1 / σ (k' + 2)) • ((1 + ε (k' + 2)) • E₀ - (1 + ε (k' + 1)) • E₀) = 0
        rw [hadj_y, finTwoDiagCost_def]
        change μ (k' + 2) • (E₀ + E₁) + (2 - μ (k' + 2)) • E₁ - (E₀ + (2 : ℝ) • E₁) -
            (1 / σ (k' + 2)) • ((1 + ε (k' + 2)) • E₀ - (1 + ε (k' + 1)) • E₀) = 0
        have hcoeff : μ (k' + 2) - 1 = (1 / σ (k' + 2)) * (ε (k' + 2) - ε (k' + 1)) := by
          dsimp only [μ]; ring
        have hsimp :
            μ (k' + 2) • (E₀ + E₁) + (2 - μ (k' + 2)) • E₁ - (E₀ + (2 : ℝ) • E₁) -
              (1 / σ (k' + 2)) • ((1 + ε (k' + 2)) • E₀ - (1 + ε (k' + 1)) • E₀) =
            ((μ (k' + 2) - 1) - (1 / σ (k' + 2)) * (ε (k' + 2) - ε (k' + 1))) • E₀ := by
          module
        rw [hsimp, hcoeff, sub_self, zero_smul]
      · change inner ℝ ((1 + ε (k' + 2)) • E₀) ((2 - μ (k' + 2)) • E₁) = 0
        rw [inner_smul_left, inner_smul_right, hinner01, mul_zero, mul_zero]
  have hy_bound : ∀ k, ‖y k‖ ≤ 2 := by
    intro k
    dsimp only [y]
    rw [norm_finOne_euclid]
    match k with
    | 0 => dsimp only [μ]; norm_num
    | 1 => dsimp only [μ]; norm_num
    | k' + 2 =>
      dsimp only [μ]
      have hσ_ge1 : 1 ≤ σ (k' + 2) := by
        dsimp only [σ]; linarith [Nat.cast_nonneg (α := ℝ) (k' + 2)]
      have hdiff_le : ε (k' + 2) - ε (k' + 1) ≤ 0 := sub_nonpos.mpr (hε_anti (k' + 1))
      have hdiff_ge : -1 ≤ ε (k' + 2) - ε (k' + 1) := by
        linarith [hε_pos (k' + 2), hε_le_one (k' + 1)]
      have hdiv_le : (ε (k' + 2) - ε (k' + 1)) / σ (k' + 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg hdiff_le (by linarith)
      have hdiv_ge : -1 ≤ (ε (k' + 2) - ε (k' + 1)) / σ (k' + 2) := by
        rw [le_div_iff₀ (by linarith)]; linarith
      rw [abs_le]
      constructor <;> linarith
  have hX0_ne : X 0 ≠ E₀ := by
    intro heq
    have h11 : (X 0).toMatrix 1 1 = E₀.toMatrix 1 1 := congrArg (fun M ↦ M.toMatrix 1 1) heq
    simp only [X, E₀, E₁, map_smul, map_add, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul,
      Matrix.SymmFrobenius.toMatrix_symmSingle_apply] at h11
    norm_num at h11
  have hinexact : ∀ k, 1 ≤ k → 0 < ‖A (X k) - b‖ := by
    intro k hk
    cases k with
    | zero => omega
    | succ k' =>
      change 0 < ‖A ((1 + ε (k' + 1)) • E₀) - b‖
      rw [hAE₀, add_sub_cancel_left, norm_finOne_euclid, abs_of_pos (hε_pos (k' + 1))]
      exact hε_pos (k' + 1)
  exact ⟨σ, ε, X, y, S, hseq, hy_bound, finTwo_sdp_kkt_and_slater_witness.2.2.2.1,
    hX0_ne, hinexact⟩

end FinTwoIpgmWitness

end Papers.arxiv_2105_14033
