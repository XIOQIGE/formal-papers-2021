module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ken Kobayashi, Yuichi Takano, and
Kazuhide Nakata, "Cardinality-constrained Distributionally Robust Portfolio Optimization",
arXiv:2112.12454 (2021-12-23), https://arxiv.org/abs/2112.12454. Original paper copyright (c) 2021
Ken Kobayashi, Yuichi Takano, and Kazuhide Nakata, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2112_12454.PortfolioSetup

import PaperLib.Optimization.Conic.Duality
import PaperLib.Optimization.Conic.SemidefiniteCone
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.Order
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Cardinality-Constrained Distributionally Robust Portfolio Optimization: MISDO Reformulation

Formalization of Section 2.4 of Ken Kobayashi, Yuichi Takano, and Kazuhide Nakata,
*Cardinality-constrained Distributionally Robust Portfolio Optimization* (`arXiv:2112.12454`).

This module develops weak and strong Delage–Ye moment duality on general measurable spaces
$(\Omega, \mathcal{F})$ with support $\mathbb{R}^N$ (`Function.Surjective ξRV`), continuity and
global attainment of the worst-case portfolio problem, and optimal-value / global-minimizer
equivalence between the distributionally robust portfolio optimization problem
`\eqref{prob:card_constrained_dist_robust}` and its mixed-integer semidefinite optimization (MISDO)
reformulation `\eqref{prob:reg_dist_robust_primal}`.

## Main declarations

- `Papers.arxiv_2112_12454.IsDROFeasible`, `Papers.arxiv_2112_12454.IsInnerDualFeasible`,
  `Papers.arxiv_2112_12454.innerDualObj`, `Papers.arxiv_2112_12454.IsMISDOFeasible`,
  `Papers.arxiv_2112_12454.misdoObj`.
- `Papers.arxiv_2112_12454.trace_mul_eq_sum_of_isSymm`,
  `Papers.arxiv_2112_12454.integral_portfolioLoss_le_innerDualObj`,
  `Papers.arxiv_2112_12454.worstCaseExpectedLoss_le_innerDualObj`.
- `Papers.arxiv_2112_12454.exists_innerDual_eq_worstCaseExpectedLoss`,
  `Papers.arxiv_2112_12454.sInf_innerDualObj_eq_worstCaseExpectedLoss`,
  `Papers.arxiv_2112_12454.sInf_droPortfolioObj_eq_sInf_misdoObj`,
  `Papers.arxiv_2112_12454.isMinOn_droPortfolio_iff_exists_isMinOn_misdo`,
  `Papers.arxiv_2112_12454.exists_innerDual_eq_worstCaseExpectedLoss_id`.
- `Papers.arxiv_2112_12454.continuous_worstCaseExpectedLoss`,
  `Papers.arxiv_2112_12454.exists_isMinOn_droPortfolio_of_mem_binaryCardSet`,
  `Papers.arxiv_2112_12454.exists_isMinOn_droPortfolio`.

## Source correspondence

- `main.tex` Section 2.4:
  - Eq. `\eqref{prob:card_constrained_dist_robust}` and `\eqref{prob:reg_dist_robust_primal}`
    (lines 332–362) → `IsDROFeasible`, `IsInnerDualFeasible`, `innerDualObj`, `IsMISDOFeasible`,
    `misdoObj`, `worstCaseExpectedLoss_le_innerDualObj`,
    `exists_innerDual_eq_worstCaseExpectedLoss`, `sInf_innerDualObj_eq_worstCaseExpectedLoss`,
    `sInf_droPortfolioObj_eq_sInf_misdoObj`, `isMinOn_droPortfolio_iff_exists_isMinOn_misdo`.

## Formalization Notes

None in Section 2.4.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal Matrix MatrixOrder InnerProductSpace

namespace Papers.arxiv_2112_12454

/-! ### 2.4 MISDO Reformulation and Delage–Ye Strong Moment Duality -/

section DelageYeMISDO

/-- Feasibility predicate for the distributionally robust problem
`\eqref{prob:card_constrained_dist_robust}`. -/
def IsDROFeasible (N k : ℕ) (x z : Fin N → ℝ) : Prop :=
  x ∈ portfolioSimplex N ∧ z ∈ binaryCardSet N k ∧ ∀ n : Fin N, z n = 0 → x n = 0

lemma isDROFeasible_def (N k : ℕ) (x z : Fin N → ℝ) :
    IsDROFeasible N k x z =
      (x ∈ portfolioSimplex N ∧ z ∈ binaryCardSet N k ∧ ∀ n : Fin N, z n = 0 → x n = 0) := rfl

@[simp, grind =] lemma isDROFeasible_iff {N k : ℕ} {x z : Fin N → ℝ} :
    IsDROFeasible N k x z ↔
      x ∈ portfolioSimplex N ∧ z ∈ binaryCardSet N k ∧ ∀ n : Fin N, z n = 0 → x n = 0 := Iff.rfl

/-- Feasibility of the Delage–Ye inner dual tuple `(P, Q, p, q, r, s)` for fixed portfolio `x`. -/
def IsInnerDualFeasible {N L : ℕ} (μhat : Fin N → ℝ) (a b : Fin L → ℝ) (x : Fin N → ℝ)
    (P Q : Matrix (Fin N) (Fin N) ℝ) (p q : Fin N → ℝ) (r s : ℝ) : Prop :=
  P.IsSymm ∧ Q.IsSymm ∧
    p = -((1 / 2 : ℝ) • q) - Q *ᵥ μhat ∧
    (∀ ℓ : Fin L,
      (Matrix.fromBlocks Q
        (Matrix.replicateCol Unit ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • (a ℓ • x)))
        (Matrix.replicateRow Unit ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • (a ℓ • x)))
        (Matrix.of fun (_ _ : Unit) ↦ r + b ℓ)).PosSemidef) ∧
    (Matrix.fromBlocks P (Matrix.replicateCol Unit p) (Matrix.replicateRow Unit p)
      (Matrix.of fun (_ _ : Unit) ↦ s)).PosSemidef

lemma isInnerDualFeasible_def {N L : ℕ} (μhat : Fin N → ℝ) (a b : Fin L → ℝ) (x : Fin N → ℝ)
    (P Q : Matrix (Fin N) (Fin N) ℝ) (p q : Fin N → ℝ) (r s : ℝ) :
    IsInnerDualFeasible μhat a b x P Q p q r s =
      (P.IsSymm ∧ Q.IsSymm ∧
        p = -((1 / 2 : ℝ) • q) - Q *ᵥ μhat ∧
        (∀ ℓ : Fin L,
          (Matrix.fromBlocks Q
            (Matrix.replicateCol Unit ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • (a ℓ • x)))
            (Matrix.replicateRow Unit ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • (a ℓ • x)))
            (Matrix.of fun (_ _ : Unit) ↦ r + b ℓ)).PosSemidef) ∧
        (Matrix.fromBlocks P (Matrix.replicateCol Unit p) (Matrix.replicateRow Unit p)
          (Matrix.of fun (_ _ : Unit) ↦ s)).PosSemidef) := rfl

@[simp, grind =] lemma isInnerDualFeasible_iff {N L : ℕ} {μhat : Fin N → ℝ} {a b : Fin L → ℝ}
    {x : Fin N → ℝ} {P Q : Matrix (Fin N) (Fin N) ℝ} {p q : Fin N → ℝ} {r s : ℝ} :
    IsInnerDualFeasible μhat a b x P Q p q r s ↔
      P.IsSymm ∧ Q.IsSymm ∧
        p = -((1 / 2 : ℝ) • q) - Q *ᵥ μhat ∧
        (∀ ℓ : Fin L,
          (Matrix.fromBlocks Q
            (Matrix.replicateCol Unit ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • (a ℓ • x)))
            (Matrix.replicateRow Unit ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • (a ℓ • x)))
            (Matrix.of fun (_ _ : Unit) ↦ r + b ℓ)).PosSemidef) ∧
        (Matrix.fromBlocks P (Matrix.replicateCol Unit p) (Matrix.replicateRow Unit p)
          (Matrix.of fun (_ _ : Unit) ↦ s)).PosSemidef := Iff.rfl

/-- Objective of the Delage–Ye inner dual problem `\eqref{prob:reg_dist_robust_primal}` (without
regularization term). -/
def innerDualObj {N : ℕ} (μhat : Fin N → ℝ) (sigmaHat : Matrix (Fin N) (Fin N) ℝ)
    (κ₁ κ₂ : ℝ) (P Q : Matrix (Fin N) (Fin N) ℝ) (p : Fin N → ℝ) (r s : ℝ) : ℝ :=
  ((κ₂ • sigmaHat - Matrix.vecMulVec μhat μhat) * Q).trace + r +
    (sigmaHat * P).trace - 2 * (μhat ⬝ᵥ p) + κ₁ * s

lemma innerDualObj_def {N : ℕ} (μhat : Fin N → ℝ) (sigmaHat : Matrix (Fin N) (Fin N) ℝ)
    (κ₁ κ₂ : ℝ) (P Q : Matrix (Fin N) (Fin N) ℝ) (p : Fin N → ℝ) (r s : ℝ) :
    innerDualObj μhat sigmaHat κ₁ κ₂ P Q p r s =
      ((κ₂ • sigmaHat - Matrix.vecMulVec μhat μhat) * Q).trace + r +
        (sigmaHat * P).trace - 2 * (μhat ⬝ᵥ p) + κ₁ * s := rfl

/-- Feasibility predicate for the full MISDO reformulation `\eqref{prob:reg_dist_robust_primal}`. -/
def IsMISDOFeasible {N L : ℕ} (k : ℕ) (μhat : Fin N → ℝ) (a b : Fin L → ℝ)
    (x : Fin N → ℝ) (P Q : Matrix (Fin N) (Fin N) ℝ) (p q : Fin N → ℝ)
    (r s : ℝ) (z : Fin N → ℝ) : Prop :=
  IsInnerDualFeasible μhat a b x P Q p q r s ∧ IsDROFeasible N k x z

lemma isMISDOFeasible_def {N L : ℕ} (k : ℕ) (μhat : Fin N → ℝ) (a b : Fin L → ℝ)
    (x : Fin N → ℝ) (P Q : Matrix (Fin N) (Fin N) ℝ) (p q : Fin N → ℝ)
    (r s : ℝ) (z : Fin N → ℝ) :
    IsMISDOFeasible k μhat a b x P Q p q r s z =
      (IsInnerDualFeasible μhat a b x P Q p q r s ∧ IsDROFeasible N k x z) := rfl

@[simp, grind =] lemma isMISDOFeasible_iff {N L : ℕ} {k : ℕ} {μhat : Fin N → ℝ} {a b : Fin L → ℝ}
    {x : Fin N → ℝ} {P Q : Matrix (Fin N) (Fin N) ℝ} {p q : Fin N → ℝ}
    {r s : ℝ} {z : Fin N → ℝ} :
    IsMISDOFeasible k μhat a b x P Q p q r s z ↔
      IsInnerDualFeasible μhat a b x P Q p q r s ∧ IsDROFeasible N k x z := Iff.rfl

/-- Objective function of the MISDO reformulation `\eqref{prob:reg_dist_robust_primal}`. -/
noncomputable def misdoObj {N : ℕ} (μhat : Fin N → ℝ) (sigmaHat : Matrix (Fin N) (Fin N) ℝ)
    (κ₁ κ₂ γ : ℝ) (x : Fin N → ℝ) (P Q : Matrix (Fin N) (Fin N) ℝ)
    (p : Fin N → ℝ) (r s : ℝ) : ℝ :=
  (1 / (2 * γ)) * (x ⬝ᵥ x) + innerDualObj μhat sigmaHat κ₁ κ₂ P Q p r s

lemma misdoObj_def {N : ℕ} (μhat : Fin N → ℝ) (sigmaHat : Matrix (Fin N) (Fin N) ℝ)
    (κ₁ κ₂ γ : ℝ) (x : Fin N → ℝ) (P Q : Matrix (Fin N) (Fin N) ℝ)
    (p : Fin N → ℝ) (r s : ℝ) :
    misdoObj μhat sigmaHat κ₁ κ₂ γ x P Q p r s =
      (1 / (2 * γ)) * (x ⬝ᵥ x) + innerDualObj μhat sigmaHat κ₁ κ₂ P Q p r s := rfl

/-- For any real matrices `A, B : Matrix n n ℝ` with `B.IsSymm`, `(A * B).trace` equals the
Frobenius entrywise sum `∑ i, ∑ j, A i j * B i j`. -/
theorem trace_mul_eq_sum_of_isSymm {n : Type*} [Fintype n] (A : Matrix n n ℝ)
    {B : Matrix n n ℝ} (hB : B.IsSymm) :
    (A * B).trace = ∑ i : n, ∑ j : n, A i j * B i j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hB.apply i j]

private lemma trace_vecMulVec_mul_of_isSymm {N : ℕ} (u : Fin N → ℝ)
    {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q.IsSymm) :
    (Matrix.vecMulVec u u * Q).trace = u ⬝ᵥ (Q *ᵥ u) := by
  rw [trace_mul_eq_sum_of_isSymm _ hQ]
  simp only [Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma dotProduct_mulVec_comm {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q.IsSymm)
    (u v : Fin N → ℝ) :
    u ⬝ᵥ (Q *ᵥ v) = v ⬝ᵥ (Q *ᵥ u) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hQ.apply i j]; ring

private lemma fromBlocks_arrow_quad_eq {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ)
    (c : ℝ) (w : Fin N ⊕ Unit → ℝ) :
    star w ⬝ᵥ (Matrix.fromBlocks Q (Matrix.replicateCol Unit v)
      (Matrix.replicateRow Unit v) (Matrix.of fun (_ _ : Unit) ↦ c)) *ᵥ w =
      (fun i ↦ w (Sum.inl i)) ⬝ᵥ (Q *ᵥ (fun i ↦ w (Sum.inl i))) +
        2 * w (Sum.inr ()) * (v ⬝ᵥ (fun i ↦ w (Sum.inl i))) + c * w (Sum.inr ()) ^ 2 := by
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
    Fintype.sum_unique, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.replicateCol_apply,
    Matrix.replicateRow_apply, Matrix.of_apply]
  have h1 : ∑ i : Fin N, w (Sum.inl i) *
      ((∑ j : Fin N, Q i j * w (Sum.inl j)) + v i * w (Sum.inr ())) =
      (∑ i : Fin N, w (Sum.inl i) * ∑ j : Fin N, Q i j * w (Sum.inl j)) +
        w (Sum.inr ()) * ∑ i : Fin N, v i * w (Sum.inl i) := by
    calc ∑ i : Fin N, w (Sum.inl i) *
            ((∑ j : Fin N, Q i j * w (Sum.inl j)) + v i * w (Sum.inr ()))
        = ∑ i : Fin N, (w (Sum.inl i) * (∑ j : Fin N, Q i j * w (Sum.inl j)) +
            w (Sum.inr ()) * (v i * w (Sum.inl i))) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = (∑ i : Fin N, w (Sum.inl i) * ∑ j : Fin N, Q i j * w (Sum.inl j)) +
            ∑ i : Fin N, w (Sum.inr ()) * (v i * w (Sum.inl i)) := Finset.sum_add_distrib
      _ = _ := by rw [← Finset.mul_sum]
  rw [h1]
  ring

private lemma quadForm_nonneg_of_fromBlocks_posSemidef {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ}
    {v : Fin N → ℝ} {c : ℝ}
    (hPSD : (Matrix.fromBlocks Q (Matrix.replicateCol Unit v) (Matrix.replicateRow Unit v)
      (Matrix.of fun (_ _ : Unit) ↦ c)).PosSemidef) (ξ : Fin N → ℝ) :
    0 ≤ ξ ⬝ᵥ (Q *ᵥ ξ) + 2 * (v ⬝ᵥ ξ) + c := by
  let w : Fin N ⊕ Unit → ℝ := Sum.elim ξ (fun _ ↦ 1)
  have hw := hPSD.dotProduct_mulVec_nonneg w
  rw [fromBlocks_arrow_quad_eq] at hw
  simpa [w] using hw

private lemma posSemidef_of_forall_quadForm_nonneg {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ}
    (hQsymm : Q.IsSymm) (hQpsd : Q.PosSemidef) (v : Fin N → ℝ) (c : ℝ)
    (hquad : ∀ ξ : Fin N → ℝ, 0 ≤ ξ ⬝ᵥ (Q *ᵥ ξ) + 2 * (v ⬝ᵥ ξ) + c) :
    (Matrix.fromBlocks Q (Matrix.replicateCol Unit v) (Matrix.replicateRow Unit v)
      (Matrix.of fun (_ _ : Unit) ↦ c)).PosSemidef := by
  have hSymm : (Matrix.fromBlocks Q (Matrix.replicateCol Unit v) (Matrix.replicateRow Unit v)
      (Matrix.of fun (_ _ : Unit) ↦ c)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext (i | ⟨⟩) (j | ⟨⟩)
    · exact hQsymm.apply i j
    · simp
    · simp
    · rfl
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hSymm fun w ↦ ?_
  rw [fromBlocks_arrow_quad_eq]
  let ξ : Fin N → ℝ := fun i ↦ w (Sum.inl i)
  let t : ℝ := w (Sum.inr ())
  change 0 ≤ ξ ⬝ᵥ (Q *ᵥ ξ) + 2 * t * (v ⬝ᵥ ξ) + c * t ^ 2
  rcases eq_or_ne t 0 with ht0 | htne
  · rw [ht0]
    simp only [mul_zero, zero_mul, sq, add_zero]
    simpa only [star_trivial] using hQpsd.dotProduct_mulVec_nonneg ξ
  · have hq := hquad ((t⁻¹) • ξ)
    have hscale : ((t⁻¹) • ξ) ⬝ᵥ (Q *ᵥ ((t⁻¹) • ξ)) + 2 * (v ⬝ᵥ ((t⁻¹) • ξ)) + c =
        t⁻¹ * t⁻¹ * (ξ ⬝ᵥ (Q *ᵥ ξ) + 2 * t * (v ⬝ᵥ ξ) + c * t ^ 2) := by
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul, smul_eq_mul]
      field_simp [htne]
    rw [hscale] at hq
    have hinv2 : 0 < t⁻¹ * t⁻¹ := mul_self_pos.mpr (inv_ne_zero htne)
    nlinarith

private lemma quadForm_centered_sub {N : ℕ} {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q.IsSymm)
    (μhat p q ξ : Fin N → ℝ) (hq : p = -((1 / 2 : ℝ) • q) - Q *ᵥ μhat) :
    ξ ⬝ᵥ (Q *ᵥ ξ) + q ⬝ᵥ ξ =
      (ξ - μhat) ⬝ᵥ (Q *ᵥ (ξ - μhat)) - μhat ⬝ᵥ (Q *ᵥ μhat) -
        2 * (μhat ⬝ᵥ p) - 2 * (p ⬝ᵥ (ξ - μhat)) := by
  have hQcomm := dotProduct_mulVec_comm hQ μhat ξ
  have hQcomm' := dotProduct_mulVec_comm hQ μhat (ξ - μhat)
  have hsplit : ξ ⬝ᵥ (Q *ᵥ ξ) =
      (ξ - μhat) ⬝ᵥ (Q *ᵥ (ξ - μhat)) + 2 * (ξ ⬝ᵥ (Q *ᵥ μhat)) - μhat ⬝ᵥ (Q *ᵥ μhat) := by
    have hlin : (ξ - μhat) ⬝ᵥ (Q *ᵥ (ξ - μhat)) =
        ξ ⬝ᵥ (Q *ᵥ ξ) - ξ ⬝ᵥ (Q *ᵥ μhat) - μhat ⬝ᵥ (Q *ᵥ ξ) + μhat ⬝ᵥ (Q *ᵥ μhat) := by
      simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct]; ring
    linarith [hlin, hQcomm]
  have hq_sub : q = -(2 : ℝ) • (p + Q *ᵥ μhat) := by
    ext i
    have hi := congrFun hq i
    simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    linarith
  have hqp : q ⬝ᵥ ξ = -2 * (p ⬝ᵥ (ξ - μhat)) - 2 * (μhat ⬝ᵥ p) - 2 * (ξ ⬝ᵥ (Q *ᵥ μhat)) := by
    rw [hq_sub]
    simp only [dotProduct, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    calc ∑ i : Fin N, -2 * (p i + (Q *ᵥ μhat) i) * ξ i
        = ∑ i : Fin N, (-2 * (p i * (ξ i - μhat i)) - 2 * (μhat i * p i) -
            2 * (ξ i * (Q *ᵥ μhat) i)) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = _ := by simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]
  linarith [hsplit, hqp, hQcomm']

private lemma trace_fromBlocks_mul_arrow {N : ℕ} {sigmaHat P : Matrix (Fin N) (Fin N) ℝ}
    (hP : P.IsSymm) (m p : Fin N → ℝ) (κ₁ s : ℝ) :
    ((Matrix.fromBlocks sigmaHat (Matrix.replicateCol Unit m) (Matrix.replicateRow Unit m)
        (Matrix.of fun (_ _ : Unit) ↦ κ₁)) *
      (Matrix.fromBlocks P (Matrix.replicateCol Unit p) (Matrix.replicateRow Unit p)
        (Matrix.of fun (_ _ : Unit) ↦ s))).trace =
      (sigmaHat * P).trace + 2 * (p ⬝ᵥ m) + κ₁ * s := by
  have hsym : (Matrix.fromBlocks P (Matrix.replicateCol Unit p) (Matrix.replicateRow Unit p)
      (Matrix.of fun (_ _ : Unit) ↦ s)).IsSymm := by
    ext (i | ⟨⟩) (j | ⟨⟩)
    · exact hP.apply i j
    · simp
    · simp
    · rfl
  rw [trace_mul_eq_sum_of_isSymm _ hsym]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.replicateCol_apply, Matrix.replicateRow_apply, Matrix.of_apply, dotProduct,
    Finset.sum_add_distrib]
  rw [trace_mul_eq_sum_of_isSymm _ hP]
  have hcomm : ∑ i : Fin N, m i * p i = ∑ i : Fin N, p i * m i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  linarith [hcomm]

/-- Pointwise weak duality between any feasible probability distribution `F ∈ momentUncertaintySet`
and any Delage–Ye inner dual solution `(P, Q, p, q, r, s)`. -/
theorem integral_portfolioLoss_le_innerDualObj {Ω : Type*} [MeasurableSpace Ω] {N L : ℕ}
    [NeZero L] {ξRV : Ω → Fin N → ℝ} {μhat : Fin N → ℝ}
    {sigmaHat : Matrix (Fin N) (Fin N) ℝ} (hSigma : sigmaHat.PosDef) {κ₁ κ₂ : ℝ} {a b : Fin L → ℝ}
    {x : Fin N → ℝ} {F : Measure Ω} (hF : F ∈ momentUncertaintySet ξRV μhat sigmaHat κ₁ κ₂)
    {P Q : Matrix (Fin N) (Fin N) ℝ} {p q : Fin N → ℝ} {r s : ℝ}
    (hDual : IsInnerDualFeasible μhat a b x P Q p q r s) :
    ∫ ω, portfolioLoss a b x (ξRV ω) ∂F ≤ innerDualObj μhat sigmaHat κ₁ κ₂ P Q p r s := by
  rw [mem_momentUncertaintySet_iff] at hF
  rcases hF with ⟨hprob, hmem, hm1, hm2⟩
  rw [isInnerDualFeasible_iff] at hDual
  rcases hDual with ⟨hPsymm, hQsymm, hp_eq, hLMI_L, hLMI_P⟩
  have hQpsd : Q.PosSemidef := by
    have hsub : (Matrix.fromBlocks Q
        (Matrix.replicateCol Unit ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • (a 0 • x)))
        (Matrix.replicateRow Unit ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • (a 0 • x)))
        (Matrix.of fun (_ _ : Unit) ↦ r + b 0)).submatrix
        (Sum.inl : Fin N → Fin N ⊕ Unit) (Sum.inl : Fin N → Fin N ⊕ Unit) = Q := by
      ext i j; rfl
    exact hsub ▸ (hLMI_L 0).submatrix (Sum.inl : Fin N → Fin N ⊕ Unit)
  have hint_Q : Integrable (fun ω ↦ (ξRV ω - μhat) ⬝ᵥ (Q *ᵥ (ξRV ω - μhat))) F := by
    have hsub : ∀ ω, (ξRV ω - μhat) ⬝ᵥ (Q *ᵥ (ξRV ω - μhat)) =
        ∑ i : Fin N, ∑ j : Fin N, Q i j * ((ξRV ω i - μhat i) * (ξRV ω j - μhat j)) := by
      intro ω
      simp only [dotProduct, Matrix.mulVec, Pi.sub_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hsub]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (integrable_sub_mean_mul_of_memLp hmem μhat i j).const_mul (Q i j)
  have hint_p : Integrable (fun ω ↦ p ⬝ᵥ (ξRV ω - μhat)) F := by
    simp_rw [dotProduct, Pi.sub_apply]
    exact integrable_finsetSum _ fun i _ ↦
      ((integrable_coord_of_memLp hmem i).sub (integrable_const (μhat i))).const_mul (p i)
  have hpt : ∀ ω : Ω, portfolioLoss a b x (ξRV ω) ≤
      (ξRV ω - μhat) ⬝ᵥ (Q *ᵥ (ξRV ω - μhat)) - μhat ⬝ᵥ (Q *ᵥ μhat) + r -
        2 * (μhat ⬝ᵥ p) - 2 * (p ⬝ᵥ (ξRV ω - μhat)) := by
    intro ω
    rw [portfolioLoss_le_iff]
    intro ℓ
    have hq := quadForm_nonneg_of_fromBlocks_posSemidef (hLMI_L ℓ) (ξRV ω)
    have hdot_eq : ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • (a ℓ • x)) ⬝ᵥ ξRV ω =
        (1 / 2 : ℝ) * (q ⬝ᵥ ξRV ω) + (1 / 2 : ℝ) * (a ℓ * (ξRV ω ⬝ᵥ x)) := by
      simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc ∑ i : Fin N, (1 / 2 * q i + 1 / 2 * (a ℓ * x i)) * ξRV ω i
          = ∑ i : Fin N, (1 / 2 * (q i * ξRV ω i) + 1 / 2 * (a ℓ * (ξRV ω i * x i))) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 1 / 2 * ∑ i : Fin N, q i * ξRV ω i + 1 / 2 * (a ℓ * ∑ i : Fin N, ξRV ω i * x i) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    have hQquad := quadForm_centered_sub hQsymm μhat p q (ξRV ω) hp_eq
    linarith [hq, hdot_eq, hQquad]
  have hint_rhs : Integrable (fun ω ↦
      (ξRV ω - μhat) ⬝ᵥ (Q *ᵥ (ξRV ω - μhat)) - μhat ⬝ᵥ (Q *ᵥ μhat) + r -
        2 * (μhat ⬝ᵥ p) - 2 * (p ⬝ᵥ (ξRV ω - μhat))) F :=
    (((hint_Q.sub (integrable_const _)).add (integrable_const _)).sub
      (integrable_const _)).sub (hint_p.const_mul 2)
  have hmono := integral_mono (integrable_portfolioLoss hmem a b x) hint_rhs hpt
  have hE_Q : ∫ ω, (ξRV ω - μhat) ⬝ᵥ (Q *ᵥ (ξRV ω - μhat)) ∂F =
      (secondCentralMoment F ξRV μhat * Q).trace := by
    have hsub : ∀ ω, (ξRV ω - μhat) ⬝ᵥ (Q *ᵥ (ξRV ω - μhat)) =
        ∑ i : Fin N, ∑ j : Fin N, Q i j * ((ξRV ω i - μhat i) * (ξRV ω j - μhat j)) := by
      intro ω
      simp only [dotProduct, Matrix.mulVec, Pi.sub_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hsub]
    rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦
      (integrable_sub_mean_mul_of_memLp hmem μhat i j).const_mul (Q i j)]
    have hinner : ∀ i : Fin N,
        (∫ ω, ∑ j : Fin N, Q i j * ((ξRV ω i - μhat i) * (ξRV ω j - μhat j)) ∂F) =
          ∑ j : Fin N, Q i j * secondCentralMoment F ξRV μhat i j := by
      intro i
      rw [integral_finsetSum _ fun j _ ↦
        (integrable_sub_mean_mul_of_memLp hmem μhat i j).const_mul (Q i j)]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [integral_const_mul, secondCentralMoment_apply]
    simp_rw [hinner]
    rw [trace_mul_eq_sum_of_isSymm _ hQsymm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hE_p : ∫ ω, p ⬝ᵥ (ξRV ω - μhat) ∂F = p ⬝ᵥ ((∫ ω, ξRV ω ∂F) - μhat) := by
    have hcoord : ∀ i : Fin N, (∫ ω, ξRV ω ∂F) i = ∫ ω, ξRV ω i ∂F := fun i ↦
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).integral_comp_comm
        (hmem.integrable one_le_two)).symm
    have hint_pi : ∀ i : Fin N, Integrable (fun ω ↦ p i * (ξRV ω i - μhat i)) F := fun i ↦
      have hi : Integrable (fun ω ↦ ξRV ω i - μhat i) F :=
        (integrable_coord_of_memLp hmem i).sub (integrable_const (μhat i))
      hi.const_mul (p i)
    simp_rw [dotProduct, Pi.sub_apply]
    rw [integral_finsetSum (s := Finset.univ) (f := fun i ω ↦ p i * (ξRV ω i - μhat i))
      fun i _ ↦ hint_pi i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_const_mul, integral_sub (integrable_coord_of_memLp hmem i) (integrable_const _),
      integral_const, smul_eq_mul, measureReal_def, hprob.measure_univ, ENNReal.toReal_one,
      one_mul, hcoord i]
  have hE_eq : ∫ ω, ((ξRV ω - μhat) ⬝ᵥ (Q *ᵥ (ξRV ω - μhat)) - μhat ⬝ᵥ (Q *ᵥ μhat) + r -
      2 * (μhat ⬝ᵥ p) - 2 * (p ⬝ᵥ (ξRV ω - μhat))) ∂F =
      (secondCentralMoment F ξRV μhat * Q).trace - (Matrix.vecMulVec μhat μhat * Q).trace + r -
        2 * (μhat ⬝ᵥ p) - 2 * (p ⬝ᵥ ((∫ ω, ξRV ω ∂F) - μhat)) := by
    have h1 : Integrable (fun ω ↦ (ξRV ω - μhat) ⬝ᵥ (Q *ᵥ (ξRV ω - μhat)) -
        μhat ⬝ᵥ (Q *ᵥ μhat)) F := hint_Q.sub (integrable_const _)
    have h2 : Integrable (fun ω ↦ (ξRV ω - μhat) ⬝ᵥ (Q *ᵥ (ξRV ω - μhat)) -
        μhat ⬝ᵥ (Q *ᵥ μhat) + r) F := h1.add (integrable_const _)
    have h3 : Integrable (fun ω ↦ (ξRV ω - μhat) ⬝ᵥ (Q *ᵥ (ξRV ω - μhat)) -
        μhat ⬝ᵥ (Q *ᵥ μhat) + r - 2 * (μhat ⬝ᵥ p)) F := h2.sub (integrable_const _)
    rw [integral_sub h3 (hint_p.const_mul 2), integral_sub h2 (integrable_const _),
      integral_add h1 (integrable_const _), integral_sub hint_Q (integrable_const _),
      hE_Q, integral_const, integral_const, integral_const, integral_const_mul, hE_p]
    simp only [smul_eq_mul, measureReal_def, hprob.measure_univ, ENNReal.toReal_one, one_mul,
      trace_vecMulVec_mul_of_isSymm μhat hQsymm]
  have hm2_trace : (secondCentralMoment F ξRV μhat * Q).trace ≤ ((κ₂ • sigmaHat) * Q).trace := by
    have hdiff : 0 ≤ ((κ₂ • sigmaHat - secondCentralMoment F ξRV μhat) * Q).trace :=
      (Matrix.le_iff.mp hm2).trace_mul_nonneg hQpsd
    rw [Matrix.sub_mul, Matrix.trace_sub] at hdiff
    linarith
  have hm1_trace : -(2 * (p ⬝ᵥ ((∫ ω, ξRV ω ∂F) - μhat))) ≤ (sigmaHat * P).trace + κ₁ * s := by
    let m : Fin N → ℝ := (∫ ω, ξRV ω ∂F) - μhat
    have hM1 : (Matrix.fromBlocks sigmaHat (Matrix.replicateCol Unit m)
        (Matrix.replicateRow Unit m) (Matrix.of fun (_ _ : Unit) ↦ κ₁)).PosSemidef :=
      (quadOverLin_inv_le_iff_fromBlocks hSigma m κ₁).mp hm1
    have htr := hM1.trace_mul_nonneg hLMI_P
    rw [trace_fromBlocks_mul_arrow hPsymm m p κ₁ s] at htr
    linarith
  rw [hE_eq] at hmono
  rw [innerDualObj_def, Matrix.sub_mul, Matrix.trace_sub]
  linarith

/-- Weak duality upper bound on `worstCaseExpectedLoss`. -/
theorem worstCaseExpectedLoss_le_innerDualObj {Ω : Type*} [MeasurableSpace Ω] {N L : ℕ}
    [NeZero L] {ξRV : Ω → Fin N → ℝ} (hξ : Measurable ξRV) {μhat : Fin N → ℝ}
    {sigmaHat : Matrix (Fin N) (Fin N) ℝ} (hSigma : sigmaHat.PosDef) {κ₁ κ₂ : ℝ} (hκ₁ : 0 ≤ κ₁)
    (hκ₂ : 0 ≤ κ₂) (hω₀ : ∃ ω₀ : Ω, ξRV ω₀ = μhat) {a b : Fin L → ℝ} {x : Fin N → ℝ}
    {P Q : Matrix (Fin N) (Fin N) ℝ} {p q : Fin N → ℝ} {r s : ℝ}
    (hDual : IsInnerDualFeasible μhat a b x P Q p q r s) :
    worstCaseExpectedLoss ξRV μhat sigmaHat κ₁ κ₂ a b x ≤
      innerDualObj μhat sigmaHat κ₁ κ₂ P Q p r s := by
  obtain ⟨ω₀, hω⟩ := hω₀
  have hne : (momentUncertaintySet ξRV μhat sigmaHat κ₁ κ₂).Nonempty :=
    ⟨Measure.dirac ω₀, dirac_mem_momentUncertaintySet_of_eq hξ hSigma.posSemidef hκ₁ hκ₂ hω⟩
  rw [worstCaseExpectedLoss_def]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨F, hF, rfl⟩
  exact integral_portfolioLoss_le_innerDualObj hSigma hF hDual

private lemma exists_innerDualFeasible_self {N L : ℕ} [NeZero L] (μhat : Fin N → ℝ)
    (a b : Fin L → ℝ) (x : Fin N → ℝ) :
    ∃ (P Q : Matrix (Fin N) (Fin N) ℝ) (p q : Fin N → ℝ) (r s : ℝ),
      IsInnerDualFeasible μhat a b x P Q p q r s := by
  let v : Fin L → Fin N → ℝ := fun ℓ ↦ (1 / 2 : ℝ) • (a ℓ • x)
  let c₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun ℓ : Fin L ↦ (v ℓ ⬝ᵥ v ℓ) - b ℓ
  let Q : Matrix (Fin N) (Fin N) ℝ := 1
  let P : Matrix (Fin N) (Fin N) ℝ := 1
  let q : Fin N → ℝ := 0
  let p : Fin N → ℝ := -(Q *ᵥ μhat)
  let r : ℝ := max 0 c₀
  let s : ℝ := μhat ⬝ᵥ μhat
  refine ⟨P, Q, p, q, r, s, Matrix.isSymm_one, Matrix.isSymm_one, ?_, fun ℓ ↦ ?_, ?_⟩
  · simp [p, q]
  · rw [show (1 / 2 : ℝ) • q + (1 / 2 : ℝ) • (a ℓ • x) = v ℓ by simp [q, v]]
    refine posSemidef_of_forall_quadForm_nonneg Matrix.isSymm_one Matrix.PosDef.one.posSemidef
      (v ℓ) (r + b ℓ) fun ξ ↦ ?_
    have hle : v ℓ ⬝ᵥ v ℓ - b ℓ ≤ r :=
      (Finset.le_sup' (fun ℓ' : Fin L ↦ (v ℓ' ⬝ᵥ v ℓ') - b ℓ') (Finset.mem_univ ℓ)).trans
        (le_max_right 0 c₀)
    have hsq : 0 ≤ (ξ + v ℓ) ⬝ᵥ (ξ + v ℓ) :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    have hexp : (ξ + v ℓ) ⬝ᵥ (ξ + v ℓ) =
        ξ ⬝ᵥ (Q *ᵥ ξ) + 2 * (v ℓ ⬝ᵥ ξ) + (v ℓ ⬝ᵥ v ℓ) := by
      simp only [Q, Matrix.one_mulVec, dotProduct, Pi.add_apply]
      calc ∑ i : Fin N, (ξ i + v ℓ i) * (ξ i + v ℓ i)
          = ∑ i : Fin N, (ξ i * ξ i + 2 * (v ℓ i * ξ i) + v ℓ i * v ℓ i) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
        _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith [hsq, hexp, hle]
  · refine posSemidef_of_forall_quadForm_nonneg Matrix.isSymm_one Matrix.PosDef.one.posSemidef
      p s fun ξ ↦ ?_
    have hp' : p = -μhat := by simp [p, Q]
    have hsq : 0 ≤ (ξ - μhat) ⬝ᵥ (ξ - μhat) :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    have hexp : (ξ - μhat) ⬝ᵥ (ξ - μhat) = ξ ⬝ᵥ (P *ᵥ ξ) + 2 * (p ⬝ᵥ ξ) + s := by
      rw [hp']
      simp only [P, s, Matrix.one_mulVec, dotProduct, Pi.sub_apply, Pi.neg_apply]
      calc ∑ i : Fin N, (ξ i - μhat i) * (ξ i - μhat i)
          = ∑ i : Fin N, (ξ i * ξ i + 2 * (-μhat i * ξ i) + μhat i * μhat i) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
        _ = _ := by simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith [hsq, hexp]

private noncomputable def momentVecSymm {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (μ : Measure Ω) (ξRV : Ω → Fin N → ℝ) (μhat : Fin N → ℝ) : Matrix.SymmFrobenius (Fin N) :=
  Matrix.SymmFrobenius.ofIsSymm (secondCentralMoment μ ξRV μhat)
    (isSymm_secondCentralMoment μ ξRV μhat)

private noncomputable def meanEllipsoidSymm {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    (μ : Measure Ω) (ξRV : Ω → Fin N → ℝ) (μhat : Fin N → ℝ)
    {sigmaHat : Matrix (Fin N) (Fin N) ℝ} (hSigma : sigmaHat.PosDef) (κ₁ : ℝ) :
    Matrix.SymmFrobenius (Fin N ⊕ Unit) :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.fromBlocks sigmaHat (Matrix.replicateCol Unit ((∫ ω, ξRV ω ∂μ) - μhat))
      (Matrix.replicateRow Unit ((∫ ω, ξRV ω ∂μ) - μhat))
      (Matrix.of fun (_ _ : Unit) ↦ κ₁))
    (by
      ext (i | ⟨⟩) (j | ⟨⟩)
      · exact (Matrix.isHermitian_iff_isSymm.mp hSigma.isHermitian).apply i j
      · simp
      · simp
      · rfl)

private lemma dirac_moment_blocks {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {ξRV : Ω → Fin N → ℝ} (hξ : Measurable ξRV) {μhat : Fin N → ℝ}
    {sigmaHat : Matrix (Fin N) (Fin N) ℝ} (hSigma : sigmaHat.PosDef) {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁)
    (hκ₂ : 0 < κ₂) {ω₀ : Ω} (hω₀ : ξRV ω₀ = μhat) :
    momentVecSymm (Measure.dirac ω₀) ξRV μhat = 0 ∧
      meanEllipsoidSymm (Measure.dirac ω₀) ξRV μhat hSigma κ₁ ∈
        interior (ProperCone.psdCone (Fin N ⊕ Unit) : Set _) ∧
      Matrix.SymmFrobenius.ofIsSymm (κ₂ • sigmaHat)
          ((Matrix.isHermitian_iff_isSymm.mp hSigma.isHermitian).smul κ₂) ∈
        interior (ProperCone.psdCone (Fin N) : Set _) := by
  have hM2 : momentVecSymm (Measure.dirac ω₀) ξRV μhat = 0 := by
    ext i j
    have hsm : StronglyMeasurable (fun ω ↦ (ξRV ω i - μhat i) * (ξRV ω j - μhat j)) :=
      (((measurable_pi_apply i).comp hξ).sub_const _).mul
        (((measurable_pi_apply j).comp hξ).sub_const _) |>.stronglyMeasurable
    simp [momentVecSymm, secondCentralMoment_apply, integral_dirac' _ ω₀ hsm, hω₀]
  have hM1 : meanEllipsoidSymm (Measure.dirac ω₀) ξRV μhat hSigma κ₁ ∈
      interior (ProperCone.psdCone (Fin N ⊕ Unit) : Set _) := by
    rw [ProperCone.mem_interior_psdCone_iff]
    have hint : ∫ ω, ξRV ω ∂Measure.dirac ω₀ = μhat := by
      rw [integral_dirac' _ ω₀ hξ.stronglyMeasurable, hω₀]
    have hmat : (meanEllipsoidSymm (Measure.dirac ω₀) ξRV μhat hSigma κ₁).toMatrix =
        Matrix.fromBlocks sigmaHat 0 0 (Matrix.of fun (_ _ : Unit) ↦ κ₁) := by
      ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [meanEllipsoidSymm, hint]
    rw [hmat]
    have hSymm : (Matrix.fromBlocks sigmaHat (0 : Matrix (Fin N) Unit ℝ) 0
        (Matrix.of fun (_ _ : Unit) ↦ κ₁)).IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm]
      ext (i | ⟨⟩) (j | ⟨⟩)
      · exact (Matrix.isHermitian_iff_isSymm.mp hSigma.isHermitian).apply i j
      · simp
      · simp
      · rfl
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hSymm fun w hw ↦ ?_
    have hexp : star w ⬝ᵥ (Matrix.fromBlocks sigmaHat (0 : Matrix (Fin N) Unit ℝ) 0
        (Matrix.of fun (_ _ : Unit) ↦ κ₁)) *ᵥ w =
        (w ∘ Sum.inl) ⬝ᵥ (sigmaHat *ᵥ (w ∘ Sum.inl)) + κ₁ * w (Sum.inr ()) ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_sum_type,
        Fintype.sum_unique, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
        Finset.sum_const_zero, add_zero, zero_add, Matrix.of_apply, Function.comp_apply]
      ring
    rw [hexp]
    by_cases h1 : w ∘ Sum.inl = 0
    · have h2 : w (Sum.inr ()) ≠ 0 := fun h0 ↦ hw (funext fun x ↦ by
        rcases x with i | ⟨⟩
        · exact congrFun h1 i
        · exact h0)
      rw [h1, Matrix.mulVec_zero, dotProduct_zero, zero_add]
      exact mul_pos hκ₁ (sq_pos_of_ne_zero h2)
    · have hp1 : 0 < (w ∘ Sum.inl) ⬝ᵥ (sigmaHat *ᵥ (w ∘ Sum.inl)) := by
        simpa only [star_trivial] using hSigma.dotProduct_mulVec_pos h1
      nlinarith [mul_nonneg hκ₁.le (sq_nonneg (w (Sum.inr ())))]
  have hKappaSigma : Matrix.SymmFrobenius.ofIsSymm (κ₂ • sigmaHat)
      ((Matrix.isHermitian_iff_isSymm.mp hSigma.isHermitian).smul κ₂) ∈
      interior (ProperCone.psdCone (Fin N) : Set _) := by
    rw [ProperCone.mem_interior_psdCone_iff]
    simpa using hSigma.smul hκ₂
  exact ⟨hM2, hM1, hKappaSigma⟩

private lemma sep_conic_multipliers {Ω : Type*} [MeasurableSpace Ω] {N L : ℕ} [NeZero L]
    {ξRV : Ω → Fin N → ℝ} (hξ : Measurable ξRV) {μhat : Fin N → ℝ}
    {sigmaHat : Matrix (Fin N) (Fin N) ℝ} (hSigma : sigmaHat.PosDef) {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁)
    (hκ₂ : 0 < κ₂) {ω₀ : Ω} (hω₀ : ξRV ω₀ = μhat) {a b : Fin L → ℝ} {x : Fin N → ℝ}
    {pStar r₀ γ₀ : ℝ} {Q₀ : Matrix.SymmFrobenius (Fin N)}
    {piM₀ : Matrix.SymmFrobenius (Fin N ⊕ Unit)}
    (hne0 : ¬(r₀ = 0 ∧ Q₀ = 0 ∧ piM₀ = 0 ∧ γ₀ = 0))
    (hsep : ∀ {μ : Measure Ω}, IsFiniteMeasure μ → MemLp ξRV 2 μ →
      ∀ {SQ : Matrix.SymmFrobenius (Fin N)}, SQ ∈ ProperCone.psdCone (Fin N) →
      ∀ {SP : Matrix.SymmFrobenius (Fin N ⊕ Unit)}, SP ∈ ProperCone.psdCone (Fin N ⊕ Unit) →
      ∀ {ε : ℝ}, 0 < ε →
      0 ≤ r₀ * (μ.real Set.univ - 1) +
        inner ℝ Q₀ (momentVecSymm μ ξRV μhat + SQ -
          Matrix.SymmFrobenius.ofIsSymm (κ₂ • sigmaHat)
            ((Matrix.isHermitian_iff_isSymm.mp hSigma.isHermitian).smul κ₂)) +
        inner ℝ piM₀ (SP - meanEllipsoidSymm μ ξRV μhat hSigma κ₁) +
        γ₀ * (pStar - ∫ ω, portfolioLoss a b x (ξRV ω) ∂μ + ε)) :
    Q₀ ∈ ProperCone.psdCone (Fin N) ∧ piM₀ ∈ ProperCone.psdCone (Fin N ⊕ Unit) ∧ 0 < γ₀ := by
  let kappaSigmaSymm := Matrix.SymmFrobenius.ofIsSymm (κ₂ • sigmaHat)
    ((Matrix.isHermitian_iff_isSymm.mp hSigma.isHermitian).smul κ₂)
  have hfin_d : IsFiniteMeasure (Measure.dirac ω₀) := inferInstance
  have hmem_d : MemLp ξRV 2 (Measure.dirac ω₀) := memLp_dirac_of_measurable hξ ω₀ 2
  have hγ₀_nonneg : 0 ≤ γ₀ := by
    by_contra hγ; push Not at hγ
    let A : ℝ := r₀ * ((Measure.dirac ω₀).real Set.univ - 1) +
      inner ℝ Q₀ (momentVecSymm (Measure.dirac ω₀) ξRV μhat - kappaSigmaSymm) +
      inner ℝ piM₀ (-meanEllipsoidSymm (Measure.dirac ω₀) ξRV μhat hSigma κ₁) +
      γ₀ * (pStar - ∫ ω, portfolioLoss a b x (ξRV ω) ∂Measure.dirac ω₀)
    let ε : ℝ := (|A| + 1) / (-γ₀)
    have hε : 0 < ε := div_pos (by positivity) (neg_pos.mpr hγ)
    have hle := hsep hfin_d hmem_d (ProperCone.psdCone (Fin N)).zero_mem
      (ProperCone.psdCone (Fin N ⊕ Unit)).zero_mem hε
    simp only [add_zero, zero_sub] at hle
    have hcancel : γ₀ * ε = -(|A| + 1) := by have := hγ.ne; dsimp [ε]; field_simp
    have hsplit : r₀ * ((Measure.dirac ω₀).real Set.univ - 1) +
        inner ℝ Q₀ (momentVecSymm (Measure.dirac ω₀) ξRV μhat - kappaSigmaSymm) +
        inner ℝ piM₀ (-meanEllipsoidSymm (Measure.dirac ω₀) ξRV μhat hSigma κ₁) +
        γ₀ * (pStar - ∫ ω, portfolioLoss a b x (ξRV ω) ∂Measure.dirac ω₀ + ε) = A + γ₀ * ε := by
      dsimp [A]; ring
    linarith [le_abs_self A]
  have hQ₀_mem : Q₀ ∈ ProperCone.psdCone (Fin N) := by
    rw [← ProperCone.innerDual_psdCone, ProperCone.mem_innerDual]
    intro S hS; rw [real_inner_comm]
    by_contra hneg; push Not at hneg
    let A : ℝ := r₀ * ((Measure.dirac ω₀).real Set.univ - 1) +
      inner ℝ Q₀ (momentVecSymm (Measure.dirac ω₀) ξRV μhat - kappaSigmaSymm) +
      inner ℝ piM₀ (-meanEllipsoidSymm (Measure.dirac ω₀) ξRV μhat hSigma κ₁) +
      γ₀ * (pStar - ∫ ω, portfolioLoss a b x (ξRV ω) ∂Measure.dirac ω₀ + 1)
    let t : ℝ := (|A| + 1) / (-inner ℝ Q₀ S)
    have ht : 0 < t := div_pos (by positivity) (neg_pos.mpr hneg)
    have hle := hsep hfin_d hmem_d ((ProperCone.psdCone (Fin N)).smul_mem hS ht.le)
      (ProperCone.psdCone (Fin N ⊕ Unit)).zero_mem zero_lt_one
    have hrew : momentVecSymm (Measure.dirac ω₀) ξRV μhat + t • S - kappaSigmaSymm =
        (momentVecSymm (Measure.dirac ω₀) ξRV μhat - kappaSigmaSymm) + t • S := by abel
    rw [hrew, inner_add_right, inner_smul_right, zero_sub] at hle
    have hcancel : t * inner ℝ Q₀ S = -(|A| + 1) := by have := hneg.ne; dsimp [t]; field_simp
    linarith [le_abs_self A]
  have hPi₀_mem : piM₀ ∈ ProperCone.psdCone (Fin N ⊕ Unit) := by
    rw [← ProperCone.innerDual_psdCone, ProperCone.mem_innerDual]
    intro S hS; rw [real_inner_comm]
    by_contra hneg; push Not at hneg
    let A : ℝ := r₀ * ((Measure.dirac ω₀).real Set.univ - 1) +
      inner ℝ Q₀ (momentVecSymm (Measure.dirac ω₀) ξRV μhat - kappaSigmaSymm) +
      inner ℝ piM₀ (-meanEllipsoidSymm (Measure.dirac ω₀) ξRV μhat hSigma κ₁) +
      γ₀ * (pStar - ∫ ω, portfolioLoss a b x (ξRV ω) ∂Measure.dirac ω₀ + 1)
    let t : ℝ := (|A| + 1) / (-inner ℝ piM₀ S)
    have ht : 0 < t := div_pos (by positivity) (neg_pos.mpr hneg)
    have hle := hsep hfin_d hmem_d (ProperCone.psdCone (Fin N)).zero_mem
      ((ProperCone.psdCone (Fin N ⊕ Unit)).smul_mem hS ht.le) zero_lt_one
    have hrew : t • S - meanEllipsoidSymm (Measure.dirac ω₀) ξRV μhat hSigma κ₁ =
        -meanEllipsoidSymm (Measure.dirac ω₀) ξRV μhat hSigma κ₁ + t • S := by abel
    rw [add_zero, hrew, inner_add_right, inner_smul_right] at hle
    have hcancel : t * inner ℝ piM₀ S = -(|A| + 1) := by have := hneg.ne; dsimp [t]; field_simp
    linarith [le_abs_self A]
  obtain ⟨hM2_ω₀, hM1_ω₀_int, hKappaSigma_int⟩ := dirac_moment_blocks hξ hSigma hκ₁ hκ₂ hω₀
  refine ⟨hQ₀_mem, hPi₀_mem, lt_of_le_of_ne hγ₀_nonneg fun h0 ↦ ?_⟩
  have hγ0 : γ₀ = 0 := h0.symm
  have hdirac1 : (Measure.dirac ω₀).real Set.univ = 1 := by simp [Measure.real]
  have hle := hsep hfin_d hmem_d (ProperCone.psdCone (Fin N)).zero_mem
    (ProperCone.psdCone (Fin N ⊕ Unit)).zero_mem zero_lt_one
  rw [hdirac1, sub_self, mul_zero, zero_add, hM2_ω₀, zero_add, zero_sub, zero_sub,
    inner_neg_right, inner_neg_right, hγ0, zero_mul, add_zero] at hle
  have hQ_pos : 0 ≤ inner ℝ Q₀ kappaSigmaSymm :=
    ProperCone.inner_nonneg_of_mem_psdCone hQ₀_mem (interior_subset hKappaSigma_int)
  have hPi_pos : 0 ≤ inner ℝ piM₀ (meanEllipsoidSymm (Measure.dirac ω₀) ξRV μhat hSigma κ₁) :=
    ProperCone.inner_nonneg_of_mem_psdCone hPi₀_mem (interior_subset hM1_ω₀_int)
  have hQ_zero : Q₀ = 0 := by
    by_contra hne
    have hpos := ProperCone.inner_pos_of_mem_interior_of_mem_innerDual hKappaSigma_int
      (by rwa [ProperCone.innerDual_psdCone]) hne
    rw [real_inner_comm] at hpos; linarith
  have hPi_zero : piM₀ = 0 := by
    by_contra hne
    have hpos := ProperCone.inner_pos_of_mem_interior_of_mem_innerDual hM1_ω₀_int
      (by rwa [ProperCone.innerDual_psdCone]) hne
    rw [real_inner_comm] at hpos; linarith
  have hr_nonpos : r₀ ≤ 0 := by
    have hle0 := hsep (inferInstance : IsFiniteMeasure (0 : Measure Ω)) memLp_measure_zero
      (ProperCone.psdCone (Fin N)).zero_mem (ProperCone.psdCone (Fin N ⊕ Unit)).zero_mem zero_lt_one
    simp only [measureReal_zero_apply, zero_sub, mul_neg, mul_one, hQ_zero, inner_zero_left,
      add_zero, hPi_zero, hγ0, zero_mul] at hle0
    linarith
  have hr_nonneg : 0 ≤ r₀ := by
    let μ₂ : Measure Ω := (2 : ℝ≥0∞) • Measure.dirac ω₀
    have hfin2 : IsFiniteMeasure μ₂ := ⟨by simp [μ₂]⟩
    have hmem2 : MemLp ξRV 2 μ₂ := hmem_d.smul_measure (by simp)
    have hle2 := hsep hfin2 hmem2 (ProperCone.psdCone (Fin N)).zero_mem
      (ProperCone.psdCone (Fin N ⊕ Unit)).zero_mem zero_lt_one
    have h2real : μ₂.real Set.univ = 2 := by simp [μ₂, Measure.real]
    simp only [h2real, hQ_zero, inner_zero_left, add_zero, hPi_zero, hγ0, zero_mul] at hle2
    linarith
  exact hne0 ⟨le_antisymm hr_nonpos hr_nonneg, hQ_zero, hPi_zero, hγ0⟩

private lemma extract_innerDual_of_dirac_bound {N L : ℕ} [NeZero L] {μhat : Fin N → ℝ}
    {sigmaHat : Matrix (Fin N) (Fin N) ℝ} {κ₁ κ₂ : ℝ} {a b : Fin L → ℝ} {x : Fin N → ℝ}
    {pStar : ℝ} {Q₀ : Matrix.SymmFrobenius (Fin N)} (hQ₀ : Q₀ ∈ ProperCone.psdCone (Fin N))
    {piM₀ : Matrix.SymmFrobenius (Fin N ⊕ Unit)} (hPi₀ : piM₀ ∈ ProperCone.psdCone (Fin N ⊕ Unit))
    {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (h_dirac_ineq : ∀ ξ : Fin N → ℝ,
      let Q : Matrix (Fin N) (Fin N) ℝ := γ₀⁻¹ • Q₀.toMatrix
      let piM : Matrix (Fin N ⊕ Unit) (Fin N ⊕ Unit) ℝ := γ₀⁻¹ • piM₀.toMatrix
      let P : Matrix (Fin N) (Fin N) ℝ := piM.submatrix Sum.inl Sum.inl
      let p : Fin N → ℝ := fun i ↦ piM (Sum.inl i) (Sum.inr ())
      let s : ℝ := piM (Sum.inr ()) (Sum.inr ())
      portfolioLoss a b x ξ ≤
        (ξ - μhat) ⬝ᵥ (Q *ᵥ (ξ - μhat)) - 2 * (p ⬝ᵥ (ξ - μhat)) +
          (pStar - ((κ₂ • sigmaHat) * Q).trace - (sigmaHat * P).trace - κ₁ * s)) :
    ∃ (P Q : Matrix (Fin N) (Fin N) ℝ) (p q : Fin N → ℝ) (r s : ℝ),
      IsInnerDualFeasible μhat a b x P Q p q r s ∧
        innerDualObj μhat sigmaHat κ₁ κ₂ P Q p r s = pStar := by
  let Q : Matrix (Fin N) (Fin N) ℝ := γ₀⁻¹ • Q₀.toMatrix
  let piM : Matrix (Fin N ⊕ Unit) (Fin N ⊕ Unit) ℝ := γ₀⁻¹ • piM₀.toMatrix
  let P : Matrix (Fin N) (Fin N) ℝ := piM.submatrix Sum.inl Sum.inl
  let p : Fin N → ℝ := fun i ↦ piM (Sum.inl i) (Sum.inr ())
  let s : ℝ := piM (Sum.inr ()) (Sum.inr ())
  have hQ_psd : Q.PosSemidef :=
    (ProperCone.mem_psdCone_iff.mp hQ₀).smul (inv_nonneg.mpr hγ₀.le)
  have hPi_psd : piM.PosSemidef :=
    (ProperCone.mem_psdCone_iff.mp hPi₀).smul (inv_nonneg.mpr hγ₀.le)
  have hQ_symm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ_psd.isHermitian
  have hPi_symm : piM.IsSymm := Matrix.isHermitian_iff_isSymm.mp hPi_psd.isHermitian
  have hP_symm : P.IsSymm := hPi_symm.submatrix Sum.inl
  have hPi_eq : piM = Matrix.fromBlocks P (Matrix.replicateCol Unit p)
      (Matrix.replicateRow Unit p) (Matrix.of fun (_ _ : Unit) ↦ s) := by
    ext (i | ⟨⟩) (j | ⟨⟩)
    · rfl
    · rfl
    · exact hPi_symm.apply (Sum.inl j) (Sum.inr ())
    · rfl
  let r'' : ℝ := pStar - (((κ₂ • sigmaHat) * Q).trace + (sigmaHat * P).trace -
    2 * (μhat ⬝ᵥ p) + κ₁ * s)
  let r : ℝ := r'' + μhat ⬝ᵥ (Q *ᵥ μhat)
  let q : Fin N → ℝ := -(2 : ℝ) • (p + Q *ᵥ μhat)
  have hp_eq : p = -((1 / 2 : ℝ) • q) - Q *ᵥ μhat := by ext i; simp [q]
  have hquad_rhs : ∀ ξ : Fin N → ℝ,
      (ξ - μhat) ⬝ᵥ (Q *ᵥ (ξ - μhat)) - 2 * (p ⬝ᵥ (ξ - μhat)) +
          (pStar - ((κ₂ • sigmaHat) * Q).trace - (sigmaHat * P).trace - κ₁ * s) =
        ξ ⬝ᵥ (Q *ᵥ ξ) + q ⬝ᵥ ξ + r := by
    intro ξ
    have hsub := quadForm_centered_sub hQ_symm μhat p q ξ hp_eq
    have hpm : p ⬝ᵥ (ξ - μhat) = p ⬝ᵥ ξ - μhat ⬝ᵥ p := by
      simp only [dotProduct, Pi.sub_apply]
      calc ∑ i : Fin N, p i * (ξ i - μhat i)
          = ∑ i : Fin N, (p i * ξ i - μhat i * p i) := Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (∑ i : Fin N, p i * ξ i) - ∑ i : Fin N, μhat i * p i := by rw [Finset.sum_sub_distrib]
    have hr_def : r = pStar - ((κ₂ • sigmaHat) * Q).trace - (sigmaHat * P).trace +
        2 * (μhat ⬝ᵥ p) - κ₁ * s + μhat ⬝ᵥ (Q *ᵥ μhat) := by dsimp [r, r'']; ring
    linarith [hsub, hpm, hr_def]
  have hLMI_L : ∀ ℓ : Fin L,
      (Matrix.fromBlocks Q
        (Matrix.replicateCol Unit ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • (a ℓ • x)))
        (Matrix.replicateRow Unit ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • (a ℓ • x)))
        (Matrix.of fun (_ _ : Unit) ↦ r + b ℓ)).PosSemidef := by
    intro ℓ
    refine posSemidef_of_forall_quadForm_nonneg hQ_symm hQ_psd _ (r + b ℓ) fun ξ ↦ ?_
    have h1 := (le_portfolioLoss a b x ξ ℓ).trans (h_dirac_ineq ξ)
    rw [hquad_rhs ξ] at h1
    have hdot_eq : 2 * (((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • (a ℓ • x)) ⬝ᵥ ξ) =
        q ⬝ᵥ ξ + a ℓ * (ξ ⬝ᵥ x) := by
      simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc 2 * ∑ i : Fin N, (1 / 2 * q i + 1 / 2 * (a ℓ * x i)) * ξ i
          = ∑ i : Fin N, 2 * ((1 / 2 * q i + 1 / 2 * (a ℓ * x i)) * ξ i) := Finset.mul_sum _ _ _
        _ = ∑ i : Fin N, (q i * ξ i + a ℓ * (ξ i * x i)) :=
            Finset.sum_congr rfl fun i _ ↦ by ring
        _ = (∑ i : Fin N, q i * ξ i) + ∑ i : Fin N, a ℓ * (ξ i * x i) := Finset.sum_add_distrib
        _ = (∑ i : Fin N, q i * ξ i) + a ℓ * ∑ i : Fin N, ξ i * x i := by rw [← Finset.mul_sum]
    linarith [h1, hdot_eq]
  have hobj_eq : innerDualObj μhat sigmaHat κ₁ κ₂ P Q p r s = pStar := by
    rw [innerDualObj_def, Matrix.sub_mul, Matrix.trace_sub,
      trace_vecMulVec_mul_of_isSymm μhat hQ_symm]
    dsimp [r, r'']
    ring
  exact ⟨P, Q, p, q, r, s, ⟨hP_symm, hQ_symm, hp_eq, hLMI_L, hPi_eq ▸ hPi_psd⟩, hobj_eq⟩

/-- **Delage–Ye Strong Moment Duality and Dual Attainment**:
when `0 < κ₁`, `0 < κ₂`, `sigmaHat.PosDef`, `Measurable ξRV`, and `Function.Surjective ξRV`,
`worstCaseExpectedLoss` is attained by a feasible Delage–Ye dual solution `(P, Q, p, q, r, s)`. -/
theorem exists_innerDual_eq_worstCaseExpectedLoss {Ω : Type*} [MeasurableSpace Ω] {N L : ℕ}
    [NeZero L] {ξRV : Ω → Fin N → ℝ} (hξ : Measurable ξRV) (hSurj : Function.Surjective ξRV)
    {μhat : Fin N → ℝ} {sigmaHat : Matrix (Fin N) (Fin N) ℝ} (hSigma : sigmaHat.PosDef)
    {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (a b : Fin L → ℝ) (x : Fin N → ℝ) :
    ∃ (P Q : Matrix (Fin N) (Fin N) ℝ) (p q : Fin N → ℝ) (r s : ℝ),
      IsInnerDualFeasible μhat a b x P Q p q r s ∧
        innerDualObj μhat sigmaHat κ₁ κ₂ P Q p r s =
          worstCaseExpectedLoss ξRV μhat sigmaHat κ₁ κ₂ a b x := by
  obtain ⟨ω₀, hω₀⟩ := hSurj μhat
  have hbdd_D : BddAbove ((fun F : Measure Ω ↦ ∫ ω, portfolioLoss a b x (ξRV ω) ∂F) ''
      momentUncertaintySet ξRV μhat sigmaHat κ₁ κ₂) := by
    obtain ⟨P₀, Q₀, p₀, q₀, r₀, s₀, hfeas₀⟩ := exists_innerDualFeasible_self μhat a b x
    exact ⟨innerDualObj μhat sigmaHat κ₁ κ₂ P₀ Q₀ p₀ r₀ s₀,
      by rintro _ ⟨F, hF, rfl⟩; exact integral_portfolioLoss_le_innerDualObj hSigma hF hfeas₀⟩
  let pStar : ℝ := worstCaseExpectedLoss ξRV μhat sigmaHat κ₁ κ₂ a b x
  let H := WithLp 2 (ℝ × WithLp 2
    (Matrix.SymmFrobenius (Fin N) × WithLp 2 (Matrix.SymmFrobenius (Fin N ⊕ Unit) × ℝ)))
  let pack (α : ℝ) (Qmat : Matrix.SymmFrobenius (Fin N))
      (Pmat : Matrix.SymmFrobenius (Fin N ⊕ Unit)) (δ : ℝ) : H :=
    WithLp.toLp 2 (α, WithLp.toLp 2 (Qmat, WithLp.toLp 2 (Pmat, δ)))
  have hinner_pack (r₀ α : ℝ) (Q₀ Q₁ : Matrix.SymmFrobenius (Fin N))
      (piM₀ piM₁ : Matrix.SymmFrobenius (Fin N ⊕ Unit)) (γ₀ δ : ℝ) :
      inner ℝ (pack r₀ Q₀ piM₀ γ₀) (pack α Q₁ piM₁ δ) =
        r₀ * α + inner ℝ Q₀ Q₁ + inner ℝ piM₀ piM₁ + γ₀ * δ := by
    have h1 : inner ℝ (WithLp.toLp 2 (piM₀, γ₀)) (WithLp.toLp 2 (piM₁, δ)) =
        inner ℝ piM₀ piM₁ + γ₀ * δ := by
      rw [WithLp.prod_inner_apply]; simp [RCLike.inner_apply, mul_comm]
    have h2 : inner ℝ (WithLp.toLp 2 (Q₀, WithLp.toLp 2 (piM₀, γ₀)))
        (WithLp.toLp 2 (Q₁, WithLp.toLp 2 (piM₁, δ))) =
        inner ℝ Q₀ Q₁ + (inner ℝ piM₀ piM₁ + γ₀ * δ) := by
      rw [WithLp.prod_inner_apply, h1]
    rw [WithLp.prod_inner_apply, h2]; simp [pack, RCLike.inner_apply, mul_comm]; ring
  let kappaSigmaSymm : Matrix.SymmFrobenius (Fin N) :=
    Matrix.SymmFrobenius.ofIsSymm (κ₂ • sigmaHat)
      ((Matrix.isHermitian_iff_isSymm.mp hSigma.isHermitian).smul κ₂)
  let W : Set H :=
    {z | ∃ (μ : Measure Ω) (SQ : Matrix.SymmFrobenius (Fin N))
      (SP : Matrix.SymmFrobenius (Fin N ⊕ Unit)) (ε : ℝ),
      IsFiniteMeasure μ ∧ MemLp ξRV 2 μ ∧ SQ ∈ ProperCone.psdCone (Fin N) ∧
      SP ∈ ProperCone.psdCone (Fin N ⊕ Unit) ∧ 0 < ε ∧
      z = pack (μ.real Set.univ - 1) (momentVecSymm μ ξRV μhat + SQ - kappaSigmaSymm)
        (SP - meanEllipsoidSymm μ ξRV μhat hSigma κ₁)
        (pStar - ∫ ω, portfolioLoss a b x (ξRV ω) ∂μ + ε)}
  have hW_ne : W.Nonempty :=
    ⟨pack ((Measure.dirac ω₀).real Set.univ - 1)
        (momentVecSymm (Measure.dirac ω₀) ξRV μhat + 0 - kappaSigmaSymm)
        (0 - meanEllipsoidSymm (Measure.dirac ω₀) ξRV μhat hSigma κ₁)
        (pStar - ∫ ω, portfolioLoss a b x (ξRV ω) ∂Measure.dirac ω₀ + 1),
      Measure.dirac ω₀, 0, 0, 1, inferInstance, memLp_dirac_of_measurable hξ ω₀ 2,
      (ProperCone.psdCone (Fin N)).zero_mem, (ProperCone.psdCone (Fin N ⊕ Unit)).zero_mem,
      zero_lt_one, rfl⟩
  have hW_conv : Convex ℝ W := by
    rintro _ ⟨μ₁, SQ₁, SP₁, ε₁, hfin₁, hmem₁, hSQ₁, hSP₁, hε₁, rfl⟩
      _ ⟨μ₂, SQ₂, SP₂, ε₂, hfin₂, hmem₂, hSQ₂, hSP₂, hε₂, rfl⟩ u v hu hv huv
    let μ : Measure Ω := ENNReal.ofReal u • μ₁ + ENNReal.ofReal v • μ₂
    have hfinU : IsFiniteMeasure (ENNReal.ofReal u • μ₁) := ⟨by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ₁ Set.univ)⟩
    have hfinV : IsFiniteMeasure (ENNReal.ofReal v • μ₂) := ⟨by
      rw [smul_apply, smul_eq_mul]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top μ₂ Set.univ)⟩
    have hε : 0 < u * ε₁ + v * ε₂ := by
      rcases eq_or_lt_of_le hu with rfl | hu'
      · rw [zero_add] at huv; subst huv; linarith
      · exact add_pos_of_pos_of_nonneg (mul_pos hu' hε₁) (mul_nonneg hv hε₂.le)
    refine ⟨μ, u • SQ₁ + v • SQ₂, u • SP₁ + v • SP₂, u * ε₁ + v * ε₂, inferInstance,
      (hmem₁.smul_measure ENNReal.ofReal_ne_top).add_measure
        (hmem₂.smul_measure ENNReal.ofReal_ne_top),
      (ProperCone.psdCone (Fin N)).convex hSQ₁ hSQ₂ hu hv huv,
      (ProperCone.psdCone (Fin N ⊕ Unit)).convex hSP₁ hSP₂ hu hv huv, hε, ?_⟩
    have h_univ : μ.real Set.univ = u * μ₁.real Set.univ + v * μ₂.real Set.univ := by
      dsimp [μ]
      rw [measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _),
        measureReal_ennreal_smul_apply, measureReal_ennreal_smul_apply,
        ENNReal.toReal_ofReal hu, ENNReal.toReal_ofReal hv]
    have h_int_ξ : ∫ ω, ξRV ω ∂μ = u • ∫ ω, ξRV ω ∂μ₁ + v • ∫ ω, ξRV ω ∂μ₂ := by
      dsimp [μ]
      rw [integral_add_measure ((hmem₁.integrable one_le_two).smul_measure ENNReal.ofReal_ne_top)
          ((hmem₂.integrable one_le_two).smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hu,
        ENNReal.toReal_ofReal hv]
    have h_mom2 : momentVecSymm μ ξRV μhat =
        u • momentVecSymm μ₁ ξRV μhat + v • momentVecSymm μ₂ ξRV μhat := by
      ext i j
      simp only [momentVecSymm, Matrix.SymmFrobenius.toMatrix_ofIsSymm, secondCentralMoment_apply,
        map_add, map_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      dsimp [μ]
      rw [integral_add_measure
          ((integrable_sub_mean_mul_of_memLp hmem₁ μhat i j).smul_measure ENNReal.ofReal_ne_top)
          ((integrable_sub_mean_mul_of_memLp hmem₂ μhat i j).smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hu,
        ENNReal.toReal_ofReal hv, smul_eq_mul, smul_eq_mul]
    have h_mom1 : meanEllipsoidSymm μ ξRV μhat hSigma κ₁ =
        u • meanEllipsoidSymm μ₁ ξRV μhat hSigma κ₁ +
          v • meanEllipsoidSymm μ₂ ξRV μhat hSigma κ₁ := by
      ext (i | ⟨⟩) (j | ⟨⟩)
      · simp only [meanEllipsoidSymm, map_add, map_smul, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul]
        calc sigmaHat i j = (u + v) * sigmaHat i j := by rw [huv, one_mul]
          _ = u * sigmaHat i j + v * sigmaHat i j := by ring
      · simp only [meanEllipsoidSymm, Matrix.SymmFrobenius.toMatrix_ofIsSymm, map_add, map_smul,
          Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.fromBlocks_apply₁₂,
          Matrix.replicateCol_apply, h_int_ξ]
        calc u * (∫ ω, ξRV ω ∂μ₁) i + v * (∫ ω, ξRV ω ∂μ₂) i - μhat i
            = u * (∫ ω, ξRV ω ∂μ₁) i + v * (∫ ω, ξRV ω ∂μ₂) i - (u + v) * μhat i := by
              rw [huv, one_mul]
          _ = u * ((∫ ω, ξRV ω ∂μ₁) i - μhat i) + v * ((∫ ω, ξRV ω ∂μ₂) i - μhat i) := by ring
      · simp only [meanEllipsoidSymm, Matrix.SymmFrobenius.toMatrix_ofIsSymm, map_add, map_smul,
          Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.fromBlocks_apply₂₁,
          Matrix.replicateRow_apply, h_int_ξ]
        calc u * (∫ ω, ξRV ω ∂μ₁) j + v * (∫ ω, ξRV ω ∂μ₂) j - μhat j
            = u * (∫ ω, ξRV ω ∂μ₁) j + v * (∫ ω, ξRV ω ∂μ₂) j - (u + v) * μhat j := by
              rw [huv, one_mul]
          _ = u * ((∫ ω, ξRV ω ∂μ₁) j - μhat j) + v * ((∫ ω, ξRV ω ∂μ₂) j - μhat j) := by ring
      · simp only [meanEllipsoidSymm, map_add, map_smul, Matrix.add_apply, Matrix.smul_apply,
          smul_eq_mul]
        calc κ₁ = (u + v) * κ₁ := by rw [huv, one_mul]
          _ = u * κ₁ + v * κ₁ := by ring
    have h_loss : ∫ ω, portfolioLoss a b x (ξRV ω) ∂μ =
        u * ∫ ω, portfolioLoss a b x (ξRV ω) ∂μ₁ + v * ∫ ω, portfolioLoss a b x (ξRV ω) ∂μ₂ := by
      dsimp [μ]
      rw [integral_add_measure
          ((integrable_portfolioLoss hmem₁ a b x).smul_measure ENNReal.ofReal_ne_top)
          ((integrable_portfolioLoss hmem₂ a b x).smul_measure ENNReal.ofReal_ne_top),
        integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal hu,
        ENNReal.toReal_ofReal hv, smul_eq_mul, smul_eq_mul]
    apply (WithLp.equiv 2 _).injective
    refine Prod.ext ?_ ((WithLp.equiv 2 _).injective (Prod.ext ?_
      ((WithLp.equiv 2 _).injective (Prod.ext ?_ ?_))))
    · change u * (μ₁.real Set.univ - 1) + v * (μ₂.real Set.univ - 1) = μ.real Set.univ - 1
      rw [h_univ]; linarith
    · change u • (momentVecSymm μ₁ ξRV μhat + SQ₁ - kappaSigmaSymm) +
          v • (momentVecSymm μ₂ ξRV μhat + SQ₂ - kappaSigmaSymm) =
        momentVecSymm μ ξRV μhat + (u • SQ₁ + v • SQ₂) - kappaSigmaSymm
      rw [h_mom2]
      calc u • (momentVecSymm μ₁ ξRV μhat + SQ₁ - kappaSigmaSymm) +
            v • (momentVecSymm μ₂ ξRV μhat + SQ₂ - kappaSigmaSymm)
          = (u • momentVecSymm μ₁ ξRV μhat + v • momentVecSymm μ₂ ξRV μhat) +
              (u • SQ₁ + v • SQ₂) - (u + v) • kappaSigmaSymm := by module
        _ = _ := by rw [huv, one_smul]
    · change u • (SP₁ - meanEllipsoidSymm μ₁ ξRV μhat hSigma κ₁) +
          v • (SP₂ - meanEllipsoidSymm μ₂ ξRV μhat hSigma κ₁) =
        (u • SP₁ + v • SP₂) - meanEllipsoidSymm μ ξRV μhat hSigma κ₁
      rw [h_mom1]; module
    · change u * (pStar - ∫ ω, portfolioLoss a b x (ξRV ω) ∂μ₁ + ε₁) +
          v * (pStar - ∫ ω, portfolioLoss a b x (ξRV ω) ∂μ₂ + ε₂) =
        pStar - ∫ ω, portfolioLoss a b x (ξRV ω) ∂μ + (u * ε₁ + v * ε₂)
      rw [h_loss]
      calc u * (pStar - ∫ ω, portfolioLoss a b x (ξRV ω) ∂μ₁ + ε₁) +
            v * (pStar - ∫ ω, portfolioLoss a b x (ξRV ω) ∂μ₂ + ε₂)
          = (u + v) * pStar -
              (u * ∫ ω, portfolioLoss a b x (ξRV ω) ∂μ₁ +
                v * ∫ ω, portfolioLoss a b x (ξRV ω) ∂μ₂) + (u * ε₁ + v * ε₂) := by ring
        _ = _ := by rw [huv, one_mul]
  have h0_not_mem : (0 : H) ∉ W := by
    rintro ⟨μ, SQ, SP, ε, hfin, hmem, hSQ, hSP, hε, heq⟩
    have hz1 : μ.real Set.univ - 1 = 0 := congrArg (fun z : H ↦ z.fst) heq.symm
    have hz2 : momentVecSymm μ ξRV μhat + SQ - kappaSigmaSymm = 0 :=
      congrArg (fun z : H ↦ z.snd.fst) heq.symm
    have hz3 : SP - meanEllipsoidSymm μ ξRV μhat hSigma κ₁ = 0 :=
      congrArg (fun z : H ↦ z.snd.snd.fst) heq.symm
    have hz4 : pStar - ∫ ω, portfolioLoss a b x (ξRV ω) ∂μ + ε = 0 :=
      congrArg (fun z : H ↦ z.snd.snd.snd) heq.symm
    have hprob : IsProbabilityMeasure μ := ⟨by
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ Set.univ), ← measureReal_def,
        sub_eq_zero.mp hz1, ENNReal.ofReal_one]⟩
    have hm2 : secondCentralMoment μ ξRV μhat ≤ κ₂ • sigmaHat := by
      rw [Matrix.le_iff]
      have hmat : κ₂ • sigmaHat - secondCentralMoment μ ξRV μhat = SQ.toMatrix := by
        have := congrArg Matrix.SymmFrobenius.toMatrix hz2
        dsimp [momentVecSymm, kappaSigmaSymm] at this
        rw [map_sub, map_add, map_zero, Matrix.SymmFrobenius.toMatrix_ofIsSymm,
          Matrix.SymmFrobenius.toMatrix_ofIsSymm] at this
        ext i j
        have hij := congrFun (congrFun this i) j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.zero_apply] at hij ⊢
        linarith
      rw [hmat]; exact ProperCone.mem_psdCone_iff.mp hSQ
    have hm1 : ((∫ ω, ξRV ω ∂μ) - μhat) ⬝ᵥ (sigmaHat⁻¹ *ᵥ ((∫ ω, ξRV ω ∂μ) - μhat)) ≤ κ₁ := by
      rw [quadOverLin_inv_le_iff_fromBlocks hSigma]
      have hmat : Matrix.fromBlocks sigmaHat (Matrix.replicateCol Unit ((∫ ω, ξRV ω ∂μ) - μhat))
          (Matrix.replicateRow Unit ((∫ ω, ξRV ω ∂μ) - μhat))
          (Matrix.of fun (_ _ : Unit) ↦ κ₁) = SP.toMatrix := by
        have := congrArg Matrix.SymmFrobenius.toMatrix hz3
        have hM1 : (meanEllipsoidSymm μ ξRV μhat hSigma κ₁).toMatrix =
            Matrix.fromBlocks sigmaHat (Matrix.replicateCol Unit ((∫ ω, ξRV ω ∂μ) - μhat))
              (Matrix.replicateRow Unit ((∫ ω, ξRV ω ∂μ) - μhat))
              (Matrix.of fun (_ _ : Unit) ↦ κ₁) := rfl
        rw [map_sub, map_zero, hM1, sub_eq_zero] at this
        exact this.symm
      rw [hmat]; exact ProperCone.mem_psdCone_iff.mp hSP
    have hF_mem : μ ∈ momentUncertaintySet ξRV μhat sigmaHat κ₁ κ₂ := by
      rw [mem_momentUncertaintySet_iff]
      exact ⟨hprob, hmem, hm1, hm2⟩
    have hle : ∫ ω, portfolioLoss a b x (ξRV ω) ∂μ ≤ pStar := le_csSup hbdd_D ⟨μ, hF_mem, rfl⟩
    linarith
  obtain ⟨v, hv0, hvW⟩ := hW_conv.exists_ne_zero_forall_inner_nonneg hW_ne h0_not_mem
  let r₀ : ℝ := v.fst
  let Q₀ : Matrix.SymmFrobenius (Fin N) := v.snd.fst
  let piM₀ : Matrix.SymmFrobenius (Fin N ⊕ Unit) := v.snd.snd.fst
  let γ₀ : ℝ := v.snd.snd.snd
  have hv_eq : v = pack r₀ Q₀ piM₀ γ₀ := (WithLp.equiv 2 _).injective
    (Prod.ext rfl ((WithLp.equiv 2 _).injective (Prod.ext rfl
      ((WithLp.equiv 2 _).injective (Prod.ext rfl rfl)))))
  have hne0 : ¬(r₀ = 0 ∧ Q₀ = 0 ∧ piM₀ = 0 ∧ γ₀ = 0) := fun ⟨hr, hQ, hPi, hγ⟩ ↦
    hv0 (hv_eq.trans ((WithLp.equiv 2 _).injective (Prod.ext hr ((WithLp.equiv 2 _).injective
      (Prod.ext hQ ((WithLp.equiv 2 _).injective (Prod.ext hPi hγ)))))))
  have hsep : ∀ {μ : Measure Ω}, IsFiniteMeasure μ → MemLp ξRV 2 μ →
      ∀ {SQ : Matrix.SymmFrobenius (Fin N)}, SQ ∈ ProperCone.psdCone (Fin N) →
      ∀ {SP : Matrix.SymmFrobenius (Fin N ⊕ Unit)}, SP ∈ ProperCone.psdCone (Fin N ⊕ Unit) →
      ∀ {ε : ℝ}, 0 < ε →
      0 ≤ r₀ * (μ.real Set.univ - 1) +
        inner ℝ Q₀ (momentVecSymm μ ξRV μhat + SQ - kappaSigmaSymm) +
        inner ℝ piM₀ (SP - meanEllipsoidSymm μ ξRV μhat hSigma κ₁) +
        γ₀ * (pStar - ∫ ω, portfolioLoss a b x (ξRV ω) ∂μ + ε) := by
    intro μ hfin hmem SQ hSQ SP hSP ε hε
    have hle := hvW _ ⟨μ, SQ, SP, ε, hfin, hmem, hSQ, hSP, hε, rfl⟩
    rwa [hv_eq, hinner_pack] at hle
  obtain ⟨hQ₀_mem, hPi₀_mem, hγ₀_pos⟩ :=
    sep_conic_multipliers hξ hSigma hκ₁ hκ₂ hω₀ hne0 hsep
  let Q : Matrix (Fin N) (Fin N) ℝ := γ₀⁻¹ • Q₀.toMatrix
  let piM : Matrix (Fin N ⊕ Unit) (Fin N ⊕ Unit) ℝ := γ₀⁻¹ • piM₀.toMatrix
  let P : Matrix (Fin N) (Fin N) ℝ := piM.submatrix Sum.inl Sum.inl
  let p : Fin N → ℝ := fun i ↦ piM (Sum.inl i) (Sum.inr ())
  let s : ℝ := piM (Sum.inr ()) (Sum.inr ())
  have hPi_symm : piM.IsSymm := Matrix.isHermitian_iff_isSymm.mp
    ((ProperCone.mem_psdCone_iff.mp hPi₀_mem).smul (inv_nonneg.mpr hγ₀_pos.le)).isHermitian
  have hQ_symm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp
    ((ProperCone.mem_psdCone_iff.mp hQ₀_mem).smul (inv_nonneg.mpr hγ₀_pos.le)).isHermitian
  have hPi_eq : piM = Matrix.fromBlocks P (Matrix.replicateCol Unit p)
      (Matrix.replicateRow Unit p) (Matrix.of fun (_ _ : Unit) ↦ s) := by
    ext (i | ⟨⟩) (j | ⟨⟩)
    · rfl
    · rfl
    · exact hPi_symm.apply (Sum.inl j) (Sum.inr ())
    · rfl
  have h_dirac_ineq : ∀ ξ : Fin N → ℝ,
      portfolioLoss a b x ξ ≤
        (ξ - μhat) ⬝ᵥ (Q *ᵥ (ξ - μhat)) - 2 * (p ⬝ᵥ (ξ - μhat)) +
          (pStar - ((κ₂ • sigmaHat) * Q).trace - (sigmaHat * P).trace - κ₁ * s) := by
    intro ξ
    obtain ⟨ω, hω⟩ := hSurj ξ
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hle := mul_nonneg (inv_nonneg.mpr hγ₀_pos.le)
      (hsep (inferInstance : IsFiniteMeasure (Measure.dirac ω)) (memLp_dirac_of_measurable hξ ω 2)
        (ProperCone.psdCone (Fin N)).zero_mem (ProperCone.psdCone (Fin N ⊕ Unit)).zero_mem hε)
    have hdirac1 : (Measure.dirac ω).real Set.univ = 1 := by simp [Measure.real]
    have hint_ξ : ∫ ω', ξRV ω' ∂Measure.dirac ω = ξ := by
      rw [integral_dirac' _ ω hξ.stronglyMeasurable, hω]
    have hint_loss : ∫ ω', portfolioLoss a b x (ξRV ω') ∂Measure.dirac ω =
        portfolioLoss a b x ξ := by
      rw [integral_dirac' _ ω (stronglyMeasurable_portfolioLoss hξ a b x), hω]
    have hM2_ω : (momentVecSymm (Measure.dirac ω) ξRV μhat).toMatrix =
        Matrix.vecMulVec (ξ - μhat) (ξ - μhat) := by
      ext i j
      have hsm : StronglyMeasurable (fun ω' ↦ (ξRV ω' i - μhat i) * (ξRV ω' j - μhat j)) :=
        (((measurable_pi_apply i).comp hξ).sub_const _).mul
          (((measurable_pi_apply j).comp hξ).sub_const _) |>.stronglyMeasurable
      simp [momentVecSymm, secondCentralMoment_apply, integral_dirac' _ ω hsm, hω,
        Matrix.vecMulVec_apply]
    have hM1_ω : (meanEllipsoidSymm (Measure.dirac ω) ξRV μhat hSigma κ₁).toMatrix =
        Matrix.fromBlocks sigmaHat (Matrix.replicateCol Unit (ξ - μhat))
          (Matrix.replicateRow Unit (ξ - μhat)) (Matrix.of fun (_ _ : Unit) ↦ κ₁) := by
      ext (i | ⟨⟩) (j | ⟨⟩) <;> simp [meanEllipsoidSymm, hint_ξ]
    have hQ_inner :
        γ₀⁻¹ * inner ℝ Q₀ (momentVecSymm (Measure.dirac ω) ξRV μhat + 0 - kappaSigmaSymm) =
          (ξ - μhat) ⬝ᵥ (Q *ᵥ (ξ - μhat)) - ((κ₂ • sigmaHat) * Q).trace := by
      rw [add_zero, real_inner_comm, ← inner_smul_right]
      change inner ℝ (momentVecSymm (Measure.dirac ω) ξRV μhat - kappaSigmaSymm) (γ₀⁻¹ • Q₀) = _
      rw [Matrix.SymmFrobenius.inner_eq_trace_mul]
      have htoM : (γ₀⁻¹ • Q₀).toMatrix = Q := by simp [Q, map_smul]
      rw [htoM, map_sub, hM2_ω]
      change ((Matrix.vecMulVec (ξ - μhat) (ξ - μhat) - kappaSigmaSymm.toMatrix) * Q).trace = _
      rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.sub_mul, Matrix.trace_sub,
        trace_vecMulVec_mul_of_isSymm _ hQ_symm]
    have hPi_inner :
        γ₀⁻¹ * inner ℝ piM₀ (0 - meanEllipsoidSymm (Measure.dirac ω) ξRV μhat hSigma κ₁) =
          -((sigmaHat * P).trace + 2 * (p ⬝ᵥ (ξ - μhat)) + κ₁ * s) := by
      rw [zero_sub, inner_neg_right, mul_neg, real_inner_comm, ← inner_smul_right]
      change -inner ℝ (meanEllipsoidSymm (Measure.dirac ω) ξRV μhat hSigma κ₁) (γ₀⁻¹ • piM₀) = _
      rw [Matrix.SymmFrobenius.inner_eq_trace_mul]
      have htoM : (γ₀⁻¹ • piM₀).toMatrix = piM := by simp [piM, map_smul]
      have hP_symm : P.IsSymm := hPi_symm.submatrix Sum.inl
      rw [htoM, hM1_ω, hPi_eq, trace_fromBlocks_mul_arrow hP_symm (ξ - μhat) p κ₁ s]
    rw [hdirac1, sub_self, mul_zero, zero_add, mul_add, mul_add, ← mul_assoc,
      inv_mul_cancel₀ hγ₀_pos.ne', one_mul, hint_loss, hQ_inner, hPi_inner] at hle
    linarith
  exact extract_innerDual_of_dirac_bound hQ₀_mem hPi₀_mem hγ₀_pos h_dirac_ineq

/-- **Delage–Ye Strong Moment Duality (`sInf = worstCaseExpectedLoss`)**:
the worst-case expected loss equals the infimum of `innerDualObj` over dual-feasible tuples. -/
theorem sInf_innerDualObj_eq_worstCaseExpectedLoss {Ω : Type*} [MeasurableSpace Ω] {N L : ℕ}
    [NeZero L] {ξRV : Ω → Fin N → ℝ} (hξ : Measurable ξRV) (hSurj : Function.Surjective ξRV)
    {μhat : Fin N → ℝ} {sigmaHat : Matrix (Fin N) (Fin N) ℝ} (hSigma : sigmaHat.PosDef)
    {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (a b : Fin L → ℝ) (x : Fin N → ℝ) :
    sInf {v : ℝ | ∃ (P Q : Matrix (Fin N) (Fin N) ℝ) (p q : Fin N → ℝ) (r s : ℝ),
        IsInnerDualFeasible μhat a b x P Q p q r s ∧
          v = innerDualObj μhat sigmaHat κ₁ κ₂ P Q p r s} =
      worstCaseExpectedLoss ξRV μhat sigmaHat κ₁ κ₂ a b x := by
  obtain ⟨P, Q, p, q, r, s, hDual, heq⟩ :=
    exists_innerDual_eq_worstCaseExpectedLoss hξ hSurj hSigma hκ₁ hκ₂ a b x
  obtain ⟨ω₀, hω₀⟩ := hSurj μhat
  have hBdd : BddBelow {v : ℝ | ∃ (P Q : Matrix (Fin N) (Fin N) ℝ) (p q : Fin N → ℝ)
      (r s : ℝ), IsInnerDualFeasible μhat a b x P Q p q r s ∧
        v = innerDualObj μhat sigmaHat κ₁ κ₂ P Q p r s} := by
    refine ⟨worstCaseExpectedLoss ξRV μhat sigmaHat κ₁ κ₂ a b x, ?_⟩
    rintro _ ⟨P', Q', p', q', r', s', hDual', rfl⟩
    exact worstCaseExpectedLoss_le_innerDualObj hξ hSigma hκ₁.le hκ₂.le ⟨ω₀, hω₀⟩ hDual'
  refine le_antisymm ?_ (le_csInf ⟨_, P, Q, p, q, r, s, hDual, rfl⟩ ?_)
  · exact (csInf_le hBdd ⟨P, Q, p, q, r, s, hDual, rfl⟩).trans_eq heq
  · rintro _ ⟨P', Q', p', q', r', s', hDual', rfl⟩
    exact worstCaseExpectedLoss_le_innerDualObj hξ hSigma hκ₁.le hκ₂.le ⟨ω₀, hω₀⟩ hDual'

/-- Optimal-value equivalence between `\eqref{prob:card_constrained_dist_robust}` and the MISDO
reformulation `\eqref{prob:reg_dist_robust_primal}`. -/
theorem sInf_droPortfolioObj_eq_sInf_misdoObj {Ω : Type*} [MeasurableSpace Ω] {N L : ℕ}
    [NeZero L] {k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N)
    {ξRV : Ω → Fin N → ℝ} (hξ : Measurable ξRV) (hSurj : Function.Surjective ξRV)
    {μhat : Fin N → ℝ} {sigmaHat : Matrix (Fin N) (Fin N) ℝ} (hSigma : sigmaHat.PosDef)
    {κ₁ κ₂ γ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hγ : 0 < γ) (a b : Fin L → ℝ) :
    sInf {v : ℝ | ∃ (x z : Fin N → ℝ), IsDROFeasible N k x z ∧
        v = droPortfolioObj ξRV μhat sigmaHat κ₁ κ₂ γ a b x} =
      sInf {v : ℝ | ∃ (x : Fin N → ℝ) (P Q : Matrix (Fin N) (Fin N) ℝ) (p q : Fin N → ℝ)
        (r s : ℝ) (z : Fin N → ℝ), IsMISDOFeasible k μhat a b x P Q p q r s z ∧
          v = misdoObj μhat sigmaHat κ₁ κ₂ γ x P Q p r s} := by
  obtain ⟨z₀, hz₀⟩ := (binaryCardSet_nonempty_iff N k).mpr hkN
  have hex_i : ∃ n₀ : Fin N, z₀ n₀ = 1 := by
    by_contra hall; push Not at hall
    have hz_sum : ∑ n : Fin N, z₀ n = 0 :=
      Finset.sum_eq_zero fun n _ ↦ (hz₀.1 n).eq_zero_of_ne_one (hall n)
    have hcast : (k : ℝ) = (0 : ℕ) := by
      simpa using (mem_binaryCardSet_iff.mp hz₀).2.symm.trans hz_sum
    have hk0 : k = 0 := Nat.cast_injective hcast
    omega
  obtain ⟨n₀, hn₀⟩ := hex_i
  let x₀ : Fin N → ℝ := by classical exact fun n ↦ if n = n₀ then 1 else 0
  have hx₀_feas : IsDROFeasible N k x₀ z₀ := by
    classical
    refine ⟨(mem_portfolioSimplex_iff.mpr ⟨?_, fun n ↦ by dsimp [x₀]; split_ifs <;> norm_num⟩),
      hz₀, fun n hn ↦ ?_⟩
    · simp [x₀]
    · dsimp [x₀]; split_ifs with hnn
      · subst hnn; linarith [hn₀, hn]
      · rfl
  obtain ⟨P₀, Q₀, p₀, q₀, r₀, s₀, hDual₀, _⟩ :=
    exists_innerDual_eq_worstCaseExpectedLoss hξ hSurj hSigma hκ₁ hκ₂ a b x₀
  obtain ⟨ω₀, hω₀⟩ := hSurj μhat
  have hF₀ : Measure.dirac ω₀ ∈ momentUncertaintySet ξRV μhat sigmaHat κ₁ κ₂ :=
    dirac_mem_momentUncertaintySet_of_eq hξ hSigma.posSemidef hκ₁.le hκ₂.le hω₀
  let S_P : Set ℝ := {v : ℝ | ∃ (x z : Fin N → ℝ), IsDROFeasible N k x z ∧
    v = droPortfolioObj ξRV μhat sigmaHat κ₁ κ₂ γ a b x}
  let S_D : Set ℝ := {v : ℝ | ∃ (x : Fin N → ℝ) (P Q : Matrix (Fin N) (Fin N) ℝ) (p q : Fin N → ℝ)
    (r s : ℝ) (z : Fin N → ℝ), IsMISDOFeasible k μhat a b x P Q p q r s z ∧
      v = misdoObj μhat sigmaHat κ₁ κ₂ γ x P Q p r s}
  have hne_P : S_P.Nonempty := ⟨_, x₀, z₀, hx₀_feas, rfl⟩
  have hne_D : S_D.Nonempty := ⟨_, x₀, P₀, Q₀, p₀, q₀, r₀, s₀, z₀, ⟨hDual₀, hx₀_feas⟩, rfl⟩
  have hsub : S_P ⊆ S_D := by
    rintro _ ⟨x, z, hfeas, rfl⟩
    obtain ⟨P, Q, p, q, r, s, hDual, heq⟩ :=
      exists_innerDual_eq_worstCaseExpectedLoss hξ hSurj hSigma hκ₁ hκ₂ a b x
    exact ⟨x, P, Q, p, q, r, s, z, ⟨hDual, hfeas⟩, by rw [droPortfolioObj_def, misdoObj_def, heq]⟩
  let lb : ℝ := -(|a 0| * ∑ n : Fin N, |μhat n|) - b 0
  have hle_dro : ∀ {x z : Fin N → ℝ}, IsDROFeasible N k x z →
      lb ≤ droPortfolioObj ξRV μhat sigmaHat κ₁ κ₂ γ a b x := by
    intro x z hfeas
    have hreg : 0 ≤ (1 / (2 * γ)) * (x ⬝ᵥ x) :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ ↦ mul_self_nonneg _)
    have hbdd : BddAbove ((fun F : Measure Ω ↦ ∫ ω, portfolioLoss a b x (ξRV ω) ∂F) ''
        momentUncertaintySet ξRV μhat sigmaHat κ₁ κ₂) := by
      obtain ⟨P', Q', p', q', r', s', hDual'⟩ := exists_innerDualFeasible_self μhat a b x
      exact ⟨innerDualObj μhat sigmaHat κ₁ κ₂ P' Q' p' r' s',
        by rintro _ ⟨F, hF, rfl⟩; exact integral_portfolioLoss_le_innerDualObj hSigma hF hDual'⟩
    have hdir : portfolioLoss a b x μhat ≤ worstCaseExpectedLoss ξRV μhat sigmaHat κ₁ κ₂ a b x := by
      rw [worstCaseExpectedLoss_def]
      have hint :
          ∫ ω, portfolioLoss a b x (ξRV ω) ∂Measure.dirac ω₀ = portfolioLoss a b x μhat := by
        rw [integral_dirac' _ ω₀ (stronglyMeasurable_portfolioLoss hξ a b x), hω₀]
      exact hint ▸ le_csSup hbdd ⟨Measure.dirac ω₀, hF₀, rfl⟩
    have hx_simp := hfeas.1
    rw [mem_portfolioSimplex_iff] at hx_simp
    have hdot_le : |μhat ⬝ᵥ x| ≤ ∑ n : Fin N, |μhat n| := by
      calc |μhat ⬝ᵥ x|
          ≤ ∑ n : Fin N, |μhat n * x n| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ n : Fin N, |μhat n| * |x n| := Finset.sum_congr rfl fun n _ ↦ abs_mul _ _
        _ ≤ ∑ n : Fin N, |μhat n| * 1 := Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left
            (by rw [abs_of_nonneg (hx_simp.2 n)]; exact mem_portfolioSimplex_le_one hfeas.1 n)
            (abs_nonneg _)
        _ = ∑ n : Fin N, |μhat n| := by simp
    have hmul_le : a 0 * (μhat ⬝ᵥ x) ≤ |a 0| * ∑ n : Fin N, |μhat n| := by
      calc a 0 * (μhat ⬝ᵥ x)
          ≤ |a 0 * (μhat ⬝ᵥ x)| := le_abs_self _
        _ = |a 0| * |μhat ⬝ᵥ x| := abs_mul _ _
        _ ≤ |a 0| * ∑ n : Fin N, |μhat n| := mul_le_mul_of_nonneg_left hdot_le (abs_nonneg _)
    have hloss_lb : lb ≤ portfolioLoss a b x μhat := by
      have h0 := le_portfolioLoss a b x μhat 0
      dsimp [lb]; linarith [h0, hmul_le]
    rw [droPortfolioObj_def]; linarith [hreg, hdir, hloss_lb]
  have hbdd_P : BddBelow S_P := ⟨lb, by rintro _ ⟨x, z, hfeas, rfl⟩; exact hle_dro hfeas⟩
  have hbdd_D : BddBelow S_D := by
    refine ⟨lb, ?_⟩
    rintro _ ⟨x, P, Q, p, q, r, s, z, ⟨hDual, hfeas⟩, rfl⟩
    have hle : droPortfolioObj ξRV μhat sigmaHat κ₁ κ₂ γ a b x ≤
        misdoObj μhat sigmaHat κ₁ κ₂ γ x P Q p r s := by
      rw [droPortfolioObj_def, misdoObj_def]
      exact add_le_add_right
        (worstCaseExpectedLoss_le_innerDualObj hξ hSigma hκ₁.le hκ₂.le ⟨ω₀, hω₀⟩ hDual) _
    exact (hle_dro hfeas).trans hle
  change sInf S_P = sInf S_D
  refine le_antisymm (le_csInf hne_D ?_) (csInf_le_csInf hbdd_D hne_P hsub)
  rintro _ ⟨x, P, Q, p, q, r, s, z, ⟨hDual, hfeas⟩, rfl⟩
  have hle : droPortfolioObj ξRV μhat sigmaHat κ₁ κ₂ γ a b x ≤
      misdoObj μhat sigmaHat κ₁ κ₂ γ x P Q p r s := by
    rw [droPortfolioObj_def, misdoObj_def]
    exact add_le_add_right
      (worstCaseExpectedLoss_le_innerDualObj hξ hSigma hκ₁.le hκ₂.le ⟨ω₀, hω₀⟩ hDual) _
  exact (csInf_le hbdd_P ⟨x, z, hfeas, rfl⟩).trans hle

/-- Portfolio `(x*, z*)` is globally optimal for `\eqref{prob:card_constrained_dist_robust}`
if and only if there exist dual multipliers `(P*, Q*, p*, q*, r*, s*)` completing `(x*, ..., z*)`
to a global minimizer of `\eqref{prob:reg_dist_robust_primal}` with the same objective value. -/
theorem isMinOn_droPortfolio_iff_exists_isMinOn_misdo {Ω : Type*} [MeasurableSpace Ω] {N L : ℕ}
    [NeZero L] {k : ℕ} {ξRV : Ω → Fin N → ℝ} (hξ : Measurable ξRV) (hSurj : Function.Surjective ξRV)
    {μhat : Fin N → ℝ} {sigmaHat : Matrix (Fin N) (Fin N) ℝ} (hSigma : sigmaHat.PosDef)
    {κ₁ κ₂ γ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (a b : Fin L → ℝ)
    {xStar zStar : Fin N → ℝ} :
    (IsDROFeasible N k xStar zStar ∧
      ∀ x z : Fin N → ℝ, IsDROFeasible N k x z →
        droPortfolioObj ξRV μhat sigmaHat κ₁ κ₂ γ a b xStar ≤
          droPortfolioObj ξRV μhat sigmaHat κ₁ κ₂ γ a b x) ↔
      ∃ (P Q : Matrix (Fin N) (Fin N) ℝ) (p q : Fin N → ℝ) (r s : ℝ),
        IsMISDOFeasible k μhat a b xStar P Q p q r s zStar ∧
          (∀ x P' Q' p' q' r' s' z, IsMISDOFeasible k μhat a b x P' Q' p' q' r' s' z →
            misdoObj μhat sigmaHat κ₁ κ₂ γ xStar P Q p r s ≤
              misdoObj μhat sigmaHat κ₁ κ₂ γ x P' Q' p' r' s') ∧
          misdoObj μhat sigmaHat κ₁ κ₂ γ xStar P Q p r s =
            droPortfolioObj ξRV μhat sigmaHat κ₁ κ₂ γ a b xStar := by
  obtain ⟨ω₀, hω₀⟩ := hSurj μhat
  constructor
  · rintro ⟨hfeasStar, hmin⟩
    obtain ⟨P, Q, p, q, r, s, hDual, heq⟩ :=
      exists_innerDual_eq_worstCaseExpectedLoss hξ hSurj hSigma hκ₁ hκ₂ a b xStar
    refine ⟨P, Q, p, q, r, s, ⟨hDual, hfeasStar⟩, fun x P' Q' p' q' r' s' z ⟨hDual', hfeas⟩ ↦ ?_,
      ?_⟩
    · have h1 : misdoObj μhat sigmaHat κ₁ κ₂ γ xStar P Q p r s =
          droPortfolioObj ξRV μhat sigmaHat κ₁ κ₂ γ a b xStar := by
        rw [misdoObj_def, droPortfolioObj_def, heq]
      have h2 := hmin x z hfeas
      have h3 : droPortfolioObj ξRV μhat sigmaHat κ₁ κ₂ γ a b x ≤
          misdoObj μhat sigmaHat κ₁ κ₂ γ x P' Q' p' r' s' := by
        rw [droPortfolioObj_def, misdoObj_def]
        exact add_le_add_right
          (worstCaseExpectedLoss_le_innerDualObj hξ hSigma hκ₁.le hκ₂.le ⟨ω₀, hω₀⟩ hDual') _
      linarith
    · rw [misdoObj_def, droPortfolioObj_def, heq]
  · rintro ⟨P, Q, p, q, r, s, ⟨hDual, hfeasStar⟩, hmin, heq⟩
    refine ⟨hfeasStar, fun x z hfeas ↦ ?_⟩
    obtain ⟨P', Q', p', q', r', s', hDual', heq'⟩ :=
      exists_innerDual_eq_worstCaseExpectedLoss hξ hSurj hSigma hκ₁ hκ₂ a b x
    have h1 := hmin x P' Q' p' q' r' s' z ⟨hDual', hfeas⟩
    have h2 : misdoObj μhat sigmaHat κ₁ κ₂ γ x P' Q' p' r' s' =
        droPortfolioObj ξRV μhat sigmaHat κ₁ κ₂ γ a b x := by
      rw [misdoObj_def, droPortfolioObj_def, heq']
    linarith

/-- Canonical Euclidean specialization `Ω = (Fin N → ℝ)` and `ξRV = id` of Delage–Ye strong
duality (since `id : (Fin N → ℝ) → (Fin N → ℝ)` is measurable and surjective). -/
theorem exists_innerDual_eq_worstCaseExpectedLoss_id {N L : ℕ} [NeZero L]
    {μhat : Fin N → ℝ} {sigmaHat : Matrix (Fin N) (Fin N) ℝ} (hSigma : sigmaHat.PosDef)
    {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (a b : Fin L → ℝ) (x : Fin N → ℝ) :
    ∃ (P Q : Matrix (Fin N) (Fin N) ℝ) (p q : Fin N → ℝ) (r s : ℝ),
      IsInnerDualFeasible μhat a b x P Q p q r s ∧
        innerDualObj μhat sigmaHat κ₁ κ₂ P Q p r s =
          worstCaseExpectedLoss id μhat sigmaHat κ₁ κ₂ a b x :=
  exists_innerDual_eq_worstCaseExpectedLoss measurable_id Function.surjective_id hSigma hκ₁ hκ₂
    a b x

end DelageYeMISDO

/-! ### Continuity and Global Attainment of `droPortfolioObj` -/

section ContinuityAndAttainment

private lemma abs_integral_coord_le_of_mem_uncertainty {Ω : Type*} [MeasurableSpace Ω] {N : ℕ}
    {ξRV : Ω → Fin N → ℝ} {μhat : Fin N → ℝ} {sigmaHat : Matrix (Fin N) (Fin N) ℝ}
    {κ₁ κ₂ : ℝ} {F : Measure Ω} (hF : F ∈ momentUncertaintySet ξRV μhat sigmaHat κ₁ κ₂)
    (n : Fin N) :
    ∫ ω, |ξRV ω n| ∂F ≤ |μhat n| + 1 + κ₂ * sigmaHat n n := by
  rw [mem_momentUncertaintySet_iff] at hF
  rcases hF with ⟨hprob, hmem, -, hm2⟩
  have hdiag : (secondCentralMoment F ξRV μhat) n n ≤ (κ₂ • sigmaHat) n n := by
    rw [Matrix.le_iff] at hm2
    have hpsd := hm2.dotProduct_mulVec_nonneg (Pi.single n 1)
    simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_nonneg] at hpsd
    exact hpsd
  rw [secondCentralMoment_apply] at hdiag
  have hsq_eq : (fun ω ↦ (ξRV ω n - μhat n) * (ξRV ω n - μhat n)) =
      (fun ω ↦ (ξRV ω n - μhat n) ^ 2) := funext fun ω ↦ (sq _).symm
  have hint_sq : Integrable (fun ω ↦ (ξRV ω n - μhat n) ^ 2) F := by
    rw [← hsq_eq]; exact integrable_sub_mean_mul_of_memLp hmem μhat n n
  have hint_abs : Integrable (fun ω ↦ |ξRV ω n|) F :=
    (integrable_coord_of_memLp hmem n).abs
  have hpt : ∀ ω : Ω, |ξRV ω n| ≤ |μhat n| + 1 + (ξRV ω n - μhat n) ^ 2 := by
    intro ω
    have htri : |ξRV ω n| ≤ |μhat n| + |ξRV ω n - μhat n| := by
      have := abs_add_le (μhat n) (ξRV ω n - μhat n)
      rwa [add_sub_cancel] at this
    have hsq1 : |ξRV ω n - μhat n| ≤ 1 + (ξRV ω n - μhat n) ^ 2 := by
      nlinarith [sq_nonneg (|ξRV ω n - μhat n| - 1), sq_abs (ξRV ω n - μhat n)]
    linarith
  have hmono : ∫ ω, |ξRV ω n| ∂F ≤ ∫ ω, ((|μhat n| + 1) + (ξRV ω n - μhat n) ^ 2) ∂F :=
    integral_mono hint_abs ((integrable_const _).add hint_sq) hpt
  have hsplit : ∫ ω, ((|μhat n| + 1) + (ξRV ω n - μhat n) ^ 2) ∂F =
      (∫ ω, (|μhat n| + 1) ∂F) + ∫ ω, (ξRV ω n - μhat n) ^ 2 ∂F :=
    integral_add (integrable_const (|μhat n| + 1)) hint_sq
  rw [hsplit, integral_const, smul_eq_mul, measureReal_def, hprob.measure_univ,
    ENNReal.toReal_one, one_mul] at hmono
  rw [hsq_eq, Matrix.smul_apply, smul_eq_mul] at hdiag
  linarith

/-- Global continuity of `x ↦ worstCaseExpectedLoss ξRV μhat sigmaHat κ₁ κ₂ a b x`
on `Fin N → ℝ`. -/
theorem continuous_worstCaseExpectedLoss {Ω : Type*} [MeasurableSpace Ω] {N L : ℕ} [NeZero L]
    {ξRV : Ω → Fin N → ℝ} (hξ : Measurable ξRV) {μhat : Fin N → ℝ}
    {sigmaHat : Matrix (Fin N) (Fin N) ℝ} (hSigma : sigmaHat.PosDef) {κ₁ κ₂ : ℝ} (hκ₁ : 0 ≤ κ₁)
    (hκ₂ : 0 ≤ κ₂) (hω₀ : ∃ ω₀ : Ω, ξRV ω₀ = μhat) (a b : Fin L → ℝ) :
    Continuous (worstCaseExpectedLoss ξRV μhat sigmaHat κ₁ κ₂ a b) := by
  obtain ⟨ω₀, hω⟩ := hω₀
  have hne : (momentUncertaintySet ξRV μhat sigmaHat κ₁ κ₂).Nonempty :=
    ⟨Measure.dirac ω₀, dirac_mem_momentUncertaintySet_of_eq hξ hSigma.posSemidef hκ₁ hκ₂ hω⟩
  let Cₐ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun ℓ : Fin L ↦ |a ℓ|
  let Cξ : ℝ := ∑ n : Fin N, (|μhat n| + 1 + κ₂ * sigmaHat n n)
  let K : ℝ := Cₐ * Cξ
  have hCa_nonneg : 0 ≤ Cₐ :=
    (abs_nonneg (a 0)).trans (Finset.le_sup' (fun ℓ ↦ |a ℓ|) (Finset.mem_univ 0))
  have hdiff_pt : ∀ x y ξ : Fin N → ℝ,
      portfolioLoss a b x ξ - portfolioLoss a b y ξ ≤
        Cₐ * (∑ n : Fin N, |ξ n|) * ‖x - y‖ := by
    intro x y ξ
    rw [sub_le_iff_le_add, portfolioLoss_le_iff]
    intro ℓ
    have hyℓ := le_portfolioLoss a b y ξ ℓ
    have hdot : |a ℓ * (ξ ⬝ᵥ (y - x))| ≤ Cₐ * (∑ n : Fin N, |ξ n|) * ‖x - y‖ := by
      have ha_le : |a ℓ| ≤ Cₐ := Finset.le_sup' (fun ℓ' ↦ |a ℓ'|) (Finset.mem_univ ℓ)
      have hsum_le : |ξ ⬝ᵥ (y - x)| ≤ (∑ n : Fin N, |ξ n|) * ‖x - y‖ := by
        calc |ξ ⬝ᵥ (y - x)|
            ≤ ∑ n : Fin N, |ξ n * (y n - x n)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ n : Fin N, |ξ n| * |y n - x n| := Finset.sum_congr rfl fun n _ ↦ abs_mul _ _
          _ ≤ ∑ n : Fin N, |ξ n| * ‖x - y‖ := Finset.sum_le_sum fun n _ ↦ by
              refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
              rw [abs_sub_comm, ← Real.norm_eq_abs]
              exact norm_le_pi_norm (x - y) n
          _ = (∑ n : Fin N, |ξ n|) * ‖x - y‖ := (Finset.sum_mul _ _ _).symm
      rw [abs_mul]
      calc |a ℓ| * |ξ ⬝ᵥ (y - x)|
          ≤ Cₐ * ((∑ n : Fin N, |ξ n|) * ‖x - y‖) :=
            mul_le_mul ha_le hsum_le (abs_nonneg _) hCa_nonneg
        _ = Cₐ * (∑ n : Fin N, |ξ n|) * ‖x - y‖ := by ring
    have hlin :
        -(a ℓ * (ξ ⬝ᵥ x)) - b ℓ - (-(a ℓ * (ξ ⬝ᵥ y)) - b ℓ) = a ℓ * (ξ ⬝ᵥ (y - x)) := by
      simp only [dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
      ring
    linarith [(abs_le.mp hdot).2]
  have hdiff_wc : ∀ x y : Fin N → ℝ,
      worstCaseExpectedLoss ξRV μhat sigmaHat κ₁ κ₂ a b x -
        worstCaseExpectedLoss ξRV μhat sigmaHat κ₁ κ₂ a b y ≤ K * ‖x - y‖ := by
    intro x y
    have hbdd_y : BddAbove ((fun F : Measure Ω ↦ ∫ ω, portfolioLoss a b y (ξRV ω) ∂F) ''
        momentUncertaintySet ξRV μhat sigmaHat κ₁ κ₂) := by
      obtain ⟨P', Q', p', q', r', s', hDual'⟩ := exists_innerDualFeasible_self μhat a b y
      exact ⟨innerDualObj μhat sigmaHat κ₁ κ₂ P' Q' p' r' s',
        by rintro _ ⟨F, hF, rfl⟩; exact integral_portfolioLoss_le_innerDualObj hSigma hF hDual'⟩
    rw [worstCaseExpectedLoss_def, sub_le_iff_le_add]
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨F, hF, rfl⟩
    have hFy_le : ∫ ω, portfolioLoss a b y (ξRV ω) ∂F ≤
        worstCaseExpectedLoss ξRV μhat sigmaHat κ₁ κ₂ a b y := by
      rw [worstCaseExpectedLoss_def]; exact le_csSup hbdd_y ⟨F, hF, rfl⟩
    have hF_mem : F ∈ momentUncertaintySet ξRV μhat sigmaHat κ₁ κ₂ := hF
    rw [mem_momentUncertaintySet_iff] at hF
    rcases hF with ⟨hprob, hmem, -, -⟩
    have hint_sum : Integrable (fun ω ↦ Cₐ * (∑ n : Fin N, |ξRV ω n|) * ‖x - y‖) F :=
      ((integrable_finsetSum _ fun n _ ↦ (integrable_coord_of_memLp hmem n).abs).const_mul
        Cₐ).mul_const _
    have hmono : (∫ ω, portfolioLoss a b x (ξRV ω) ∂F) -
        (∫ ω, portfolioLoss a b y (ξRV ω) ∂F) ≤
        ∫ ω, (Cₐ * (∑ n : Fin N, |ξRV ω n|) * ‖x - y‖) ∂F := by
      have hsub := integral_sub (integrable_portfolioLoss hmem a b x)
        (integrable_portfolioLoss hmem a b y)
      have hint_mono := integral_mono
        ((integrable_portfolioLoss hmem a b x).sub (integrable_portfolioLoss hmem a b y))
        hint_sum (fun ω ↦ hdiff_pt x y (ξRV ω))
      exact hsub.symm ▸ hint_mono
    rw [integral_mul_const, integral_const_mul,
      integral_finsetSum _ fun n _ ↦ (integrable_coord_of_memLp hmem n).abs] at hmono
    have hCξ_le : ∑ n : Fin N, ∫ ω, |ξRV ω n| ∂F ≤ Cξ :=
      Finset.sum_le_sum fun n _ ↦ abs_integral_coord_le_of_mem_uncertainty hF_mem n
    have hK_le : Cₐ * (∑ n : Fin N, ∫ ω, |ξRV ω n| ∂F) * ‖x - y‖ ≤ K * ‖x - y‖ := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCξ_le hCa_nonneg)
        (norm_nonneg _)
    linarith
  rw [Metric.continuous_iff]
  intro x ε hε
  refine ⟨ε / (|K| + 1), div_pos hε (by positivity), fun y hy ↦ ?_⟩
  rw [Real.dist_eq, abs_lt]
  have h1 := hdiff_wc y x
  have h2 := hdiff_wc x y
  have hnorm_symm : ‖y - x‖ = ‖x - y‖ := norm_sub_rev y x
  have hK_le : K * ‖y - x‖ ≤ (|K| + 1) * ‖y - x‖ :=
    mul_le_mul_of_nonneg_right ((le_abs_self K).trans (by linarith)) (norm_nonneg _)
  have hK_lt : (|K| + 1) * ‖y - x‖ < ε := by
    rw [dist_eq_norm] at hy
    calc (|K| + 1) * ‖y - x‖ < (|K| + 1) * (ε / (|K| + 1)) :=
          mul_lt_mul_of_pos_left hy (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  rw [← hnorm_symm] at h2
  constructor <;> linarith

/-- Continuity of `droPortfolioObj` on `Fin N → ℝ`. -/
theorem continuous_droPortfolioObj {Ω : Type*} [MeasurableSpace Ω] {N L : ℕ} [NeZero L]
    {ξRV : Ω → Fin N → ℝ} (hξ : Measurable ξRV) {μhat : Fin N → ℝ}
    {sigmaHat : Matrix (Fin N) (Fin N) ℝ} (hSigma : sigmaHat.PosDef) {κ₁ κ₂ : ℝ} (hκ₁ : 0 ≤ κ₁)
    (hκ₂ : 0 ≤ κ₂) (hω₀ : ∃ ω₀ : Ω, ξRV ω₀ = μhat) (γ : ℝ) (a b : Fin L → ℝ) :
    Continuous (droPortfolioObj ξRV μhat sigmaHat κ₁ κ₂ γ a b) := by
  have hreg : Continuous (fun x : Fin N → ℝ ↦ (1 / (2 * γ)) * (x ⬝ᵥ x)) := by
    refine continuous_const.mul (continuous_finsetSum _ fun n _ ↦ ?_)
    exact (continuous_apply n).mul (continuous_apply n)
  have heq : droPortfolioObj ξRV μhat sigmaHat κ₁ κ₂ γ a b =
      fun x ↦ (1 / (2 * γ)) * (x ⬝ᵥ x) + worstCaseExpectedLoss ξRV μhat sigmaHat κ₁ κ₂ a b x :=
    funext fun x ↦ droPortfolioObj_def _ _ _ _ _ _ _ _ x
  rw [heq]
  exact hreg.add (continuous_worstCaseExpectedLoss hξ hSigma hκ₁ hκ₂ hω₀ a b)

/-- Existence of an optimal portfolio `x` minimizing `droPortfolioObj` for any fixed
`z ∈ binaryCardSet N k` (with `1 ≤ k`). -/
theorem exists_isMinOn_droPortfolio_of_mem_binaryCardSet {Ω : Type*} [MeasurableSpace Ω]
    {N L : ℕ} [NeZero L] {k : ℕ} (hk : 1 ≤ k)
    {ξRV : Ω → Fin N → ℝ} (hξ : Measurable ξRV) {μhat : Fin N → ℝ}
    {sigmaHat : Matrix (Fin N) (Fin N) ℝ} (hSigma : sigmaHat.PosDef) {κ₁ κ₂ : ℝ} (hκ₁ : 0 ≤ κ₁)
    (hκ₂ : 0 ≤ κ₂) (hω₀ : ∃ ω₀ : Ω, ξRV ω₀ = μhat) (γ : ℝ) (a b : Fin L → ℝ)
    {z : Fin N → ℝ} (hz : z ∈ binaryCardSet N k) :
    ∃ x ∈ {x : Fin N → ℝ | x ∈ portfolioSimplex N ∧ ∀ n : Fin N, z n = 0 → x n = 0},
      IsMinOn (droPortfolioObj ξRV μhat sigmaHat κ₁ κ₂ γ a b)
        {x : Fin N → ℝ | x ∈ portfolioSimplex N ∧ ∀ n : Fin N, z n = 0 → x n = 0} x := by
  let S_z : Set (Fin N → ℝ) :=
    {x : Fin N → ℝ | x ∈ portfolioSimplex N ∧ ∀ n : Fin N, z n = 0 → x n = 0}
  have hex_n : ∃ n₀ : Fin N, z n₀ = 1 := by
    by_contra hall; push Not at hall
    have hz_sum : ∑ n : Fin N, z n = 0 :=
      Finset.sum_eq_zero fun n _ ↦ ((mem_binaryCardSet_iff.mp hz).1 n).eq_zero_of_ne_one (hall n)
    have hcast : (k : ℝ) = (0 : ℕ) := by
      simpa using (mem_binaryCardSet_iff.mp hz).2.symm.trans hz_sum
    have hk0 : k = 0 := Nat.cast_injective hcast
    omega
  obtain ⟨n₀, hn₀⟩ := hex_n
  have hne : S_z.Nonempty := by
    classical
    refine ⟨fun n ↦ if n = n₀ then 1 else 0,
      mem_portfolioSimplex_iff.mpr ⟨by simp, fun n ↦ by split_ifs <;> norm_num⟩,
      fun n hn ↦ ?_⟩
    dsimp only
    split_ifs with hnn
    · subst hnn; linarith
    · rfl
  have hclosed : IsClosed {x : Fin N → ℝ | ∀ n : Fin N, z n = 0 → x n = 0} := by
    rw [show {x : Fin N → ℝ | ∀ n : Fin N, z n = 0 → x n = 0} =
        ⋂ n : Fin N, ⋂ (_ : z n = 0), {x : Fin N → ℝ | x n = 0} by ext x; simp]
    exact isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_apply n) continuous_const
  have hcomp : IsCompact S_z := (isCompact_portfolioSimplex N).inter_right hclosed
  exact hcomp.exists_isMinOn hne
    (continuous_droPortfolioObj hξ hSigma hκ₁ hκ₂ hω₀ γ a b).continuousOn

/-- Global optimum existence for the cardinality-constrained distributionally robust portfolio
optimization model `\eqref{prob:card_constrained_dist_robust}` whenever `1 ≤ k ≤ N`. -/
theorem exists_isMinOn_droPortfolio {Ω : Type*} [MeasurableSpace Ω] {N L : ℕ} [NeZero L]
    {k : ℕ} (hk : 1 ≤ k) (hkN : k ≤ N)
    {ξRV : Ω → Fin N → ℝ} (hξ : Measurable ξRV) {μhat : Fin N → ℝ}
    {sigmaHat : Matrix (Fin N) (Fin N) ℝ} (hSigma : sigmaHat.PosDef) {κ₁ κ₂ : ℝ} (hκ₁ : 0 ≤ κ₁)
    (hκ₂ : 0 ≤ κ₂) (hω₀ : ∃ ω₀ : Ω, ξRV ω₀ = μhat) (γ : ℝ) (a b : Fin L → ℝ) :
    ∃ xStar zStar : Fin N → ℝ, IsDROFeasible N k xStar zStar ∧
      ∀ x z : Fin N → ℝ, IsDROFeasible N k x z →
        droPortfolioObj ξRV μhat sigmaHat κ₁ κ₂ γ a b xStar ≤
          droPortfolioObj ξRV μhat sigmaHat κ₁ κ₂ γ a b x := by
  classical
  let Zfin : Finset (Fin N → ℝ) := (finite_binaryCardSet N k).toFinset
  have hZne : Zfin.Nonempty := by
    obtain ⟨z₀, hz₀⟩ := (binaryCardSet_nonempty_iff N k).mpr hkN
    exact ⟨z₀, (finite_binaryCardSet N k).mem_toFinset.mpr hz₀⟩
  choose xOf hxOf_mem hxOf_min using fun z (hz : z ∈ Zfin) ↦
    exists_isMinOn_droPortfolio_of_mem_binaryCardSet hk hξ hSigma hκ₁ hκ₂ hω₀ γ a b
      ((finite_binaryCardSet N k).mem_toFinset.mp hz)
  have hchoose : ∃ zStar, ∃ hzStar : zStar ∈ Zfin, ∀ z (hz : z ∈ Zfin),
      droPortfolioObj ξRV μhat sigmaHat κ₁ κ₂ γ a b (xOf zStar hzStar) ≤
        droPortfolioObj ξRV μhat sigmaHat κ₁ κ₂ γ a b (xOf z hz) := by
    obtain ⟨zStar, hzStar, hmin⟩ := Finset.exists_min_image Zfin
      (fun z ↦ if hz : z ∈ Zfin then droPortfolioObj ξRV μhat sigmaHat κ₁ κ₂ γ a b (xOf z hz)
        else 0) hZne
    refine ⟨zStar, hzStar, fun z hz ↦ ?_⟩
    simpa [hzStar, hz] using hmin z hz
  obtain ⟨zStar, hzStar, hminZ⟩ := hchoose
  refine ⟨xOf zStar hzStar, zStar, ⟨(hxOf_mem zStar hzStar).1,
    (finite_binaryCardSet N k).mem_toFinset.mp hzStar, (hxOf_mem zStar hzStar).2⟩, ?_⟩
  rintro x z ⟨hxSimp, hzB, hzImp⟩
  have hzF : z ∈ Zfin := (finite_binaryCardSet N k).mem_toFinset.mpr hzB
  exact (hminZ z hzF).trans (hxOf_min z hzF ⟨hxSimp, hzImp⟩)

end ContinuityAndAttainment

end Papers.arxiv_2112_12454
