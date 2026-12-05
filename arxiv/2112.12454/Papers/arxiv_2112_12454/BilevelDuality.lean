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

public import Papers.arxiv_2112_12454.Formulation

public import PaperLib.Optimization.Conic.SemidefiniteCone
public import PaperLib.Optimization.Conic.SymmFrobenius
import PaperLib.Optimization.Conic.Duality
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Matrix.Order

/-!
# Bilevel Optimization Reformulation and Lower-Level SDO Strong Duality

Formalization of Section 3.1 and Appendix A of
Ken Kobayashi, Yuichi Takano, and Kazuhide Nakata,
*Cardinality-constrained Distributionally Robust Portfolio Optimization* (`arXiv:2112.12454`).

This module establishes:
1. The diagonal asset-selection matrix $Z = \mathrm{Diag}(z)$, logical-constraint equivalence
   $x = Zx$, and optimal-value / global-minimizer equivalence between
   `\eqref{prob:reg_dist_robust_primal}` and the bilevel optimization problem
   `\eqref{prob:master}`–`\eqref{prob:lower_primal}`.
2. Weak duality, primal and dual Slater strict feasibility, strong duality, and dual/primal
   attainment for the lower-level semidefinite optimization problem `\eqref{prob:lower_primal}`
   and its dual `\eqref{prob:lower_dual}`.
3. Convexity of the extended lower-level value function $f(z)$ on $[0, 1]^N$, the subgradient
   formula $g(z) = -\frac{\gamma}{2}\omega^\star(z)\circ\omega^\star(z)$ (`\eqref{eq:subgradient}`),
   and the cutting-plane linear underestimator (`\eqref{eq:cut}`).

## Main declarations

- `Papers.arxiv_2112_12454.diagSupportMatrix`,
  `Papers.arxiv_2112_12454.IsLowerPrimalFeasible`,
  `Papers.arxiv_2112_12454.lowerPrimalObj`,
  `Papers.arxiv_2112_12454.lowerPrimalVal`,
  `Papers.arxiv_2112_12454.IsLowerDualFeasible`,
  `Papers.arxiv_2112_12454.lowerDualObj`,
  `Papers.arxiv_2112_12454.lowerDualVal`.
- `Papers.arxiv_2112_12454.sInf_misdoObj_eq_sInf_lowerPrimalVal`,
  `Papers.arxiv_2112_12454.isMinOn_misdo_iff_bilevel`,
  `Papers.arxiv_2112_12454.lowerDualObj_le_lowerPrimalObj`,
  `Papers.arxiv_2112_12454.exists_lowerDual_eq_lowerPrimalVal`,
  `Papers.arxiv_2112_12454.lowerDualVal_eq_lowerPrimalVal`,
  `Papers.arxiv_2112_12454.exists_lowerPrimal_eq_lowerPrimalVal`.
- `Papers.arxiv_2112_12454.convexOn_lowerDualVal`,
  `Papers.arxiv_2112_12454.subgradient`,
  `Papers.arxiv_2112_12454.lowerDualVal_ge_add_subgradient`.

## Source correspondence

- `main.tex` Section 3.1 and Appendix A:
  - Eq. `\eqref{prob:master}` and `\eqref{prob:lower_primal}` (lines 369–393) →
    `diagSupportMatrix`, `eq_diagSupportMatrix_mulVec_iff_zero_imp`, `IsLowerPrimalFeasible`,
    `lowerPrimalObj`, `lowerPrimalVal`, `sInf_misdoObj_eq_sInf_lowerPrimalVal`,
    `isMinOn_misdo_iff_bilevel`.
  - Theorem 1 (`\label{thm:f_dual}`, lines 395–417; proof lines 1028–1165) →
    `IsLowerDualFeasible`, `lowerDualObj`, `lowerDualVal`, `lowerDualObj_le_lowerPrimalObj`,
    `exists_lowerDual_eq_lowerPrimalVal`, `lowerDualVal_eq_lowerPrimalVal`,
    `exists_lowerPrimal_eq_lowerPrimalVal`.
  - Eq. `\eqref{eq:subgradient}` and `\eqref{eq:cut}` (lines 422–431) →
    `convexOn_lowerDualVal`, `subgradient`, `lowerDualVal_ge_add_subgradient`.

## Formalization Notes

None in Section 3.1 or Appendix A.
-/

public section

open MeasureTheory Set
open scoped BigOperators ENNReal Matrix MatrixOrder InnerProductSpace

namespace Papers.arxiv_2112_12454

/-! ### Diagonal Selection Matrix and Bilevel Reformulation -/

section BilevelReformulation

/-- Diagonal selection matrix $Z = \mathrm{Diag}(z)$ associated with `z : Fin N → ℝ`. -/
def diagSupportMatrix {N : ℕ} (z : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.diagonal z

lemma diagSupportMatrix_def {N : ℕ} (z : Fin N → ℝ) :
    diagSupportMatrix z = Matrix.diagonal z := by rfl

@[simp, grind =] lemma diagSupportMatrix_mulVec_apply {N : ℕ} (z x : Fin N → ℝ) (n : Fin N) :
    (diagSupportMatrix z *ᵥ x) n = z n * x n := by
  simp [diagSupportMatrix_def, Matrix.mulVec_diagonal]

lemma diagSupportMatrix_isSymm {N : ℕ} (z : Fin N → ℝ) : (diagSupportMatrix z).IsSymm := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [diagSupportMatrix_def]
  · simp [diagSupportMatrix_def, Matrix.diagonal_apply_ne _ hij,
      Matrix.diagonal_apply_ne _ (Ne.symm hij)]

/-- For a binary vector `z`, `z n = 0 → x n = 0` holds if and only if `x = Z *ᵥ x`. -/
theorem eq_diagSupportMatrix_mulVec_iff_zero_imp {N : ℕ} {z : Fin N → ℝ}
    (hz : Optimization.IsBinaryVec z) (x : Fin N → ℝ) :
    (∀ n : Fin N, z n = 0 → x n = 0) ↔ x = diagSupportMatrix z *ᵥ x := by
  constructor
  · intro himp
    ext n
    rw [diagSupportMatrix_mulVec_apply]
    rcases hz n with h0 | h1
    · rw [h0, zero_mul]; exact himp n h0
    · rw [h1, one_mul]
  · intro heq n hn0
    have hn := congrFun heq n
    rw [diagSupportMatrix_mulVec_apply, hn0, zero_mul] at hn
    exact hn

/-- When `x = Z *ᵥ x`, `(Z *ᵥ x) ⬝ᵥ (Z *ᵥ x)` equals `x ⬝ᵥ x`. -/
theorem dotProduct_self_eq_of_eq_diagSupportMatrix_mulVec {N : ℕ} {z x : Fin N → ℝ}
    (hx : x = diagSupportMatrix z *ᵥ x) :
    (diagSupportMatrix z *ᵥ x) ⬝ᵥ (diagSupportMatrix z *ᵥ x) = x ⬝ᵥ x := by
  rw [← hx]

/-- Feasibility predicate for the lower-level primal SDO problem `\eqref{prob:lower_primal}`. -/
def IsLowerPrimalFeasible {N L : ℕ} (μhat : Fin N → ℝ) (a b : Fin L → ℝ) (z : Fin N → ℝ)
    (x : Fin N → ℝ) (P Q : Matrix (Fin N) (Fin N) ℝ) (p q : Fin N → ℝ) (r s : ℝ) : Prop :=
  IsInnerDualFeasible μhat a b (diagSupportMatrix z *ᵥ x) P Q p q r s ∧
    (diagSupportMatrix z *ᵥ x) ∈ portfolioSimplex N

lemma isLowerPrimalFeasible_def {N L : ℕ} (μhat : Fin N → ℝ) (a b : Fin L → ℝ) (z : Fin N → ℝ)
    (x : Fin N → ℝ) (P Q : Matrix (Fin N) (Fin N) ℝ) (p q : Fin N → ℝ) (r s : ℝ) :
    IsLowerPrimalFeasible μhat a b z x P Q p q r s =
      (IsInnerDualFeasible μhat a b (diagSupportMatrix z *ᵥ x) P Q p q r s ∧
        (diagSupportMatrix z *ᵥ x) ∈ portfolioSimplex N) := by rfl

@[simp, grind =] lemma isLowerPrimalFeasible_iff {N L : ℕ} {μhat : Fin N → ℝ} {a b : Fin L → ℝ}
    {z x : Fin N → ℝ} {P Q : Matrix (Fin N) (Fin N) ℝ} {p q : Fin N → ℝ} {r s : ℝ} :
    IsLowerPrimalFeasible μhat a b z x P Q p q r s ↔
      IsInnerDualFeasible μhat a b (diagSupportMatrix z *ᵥ x) P Q p q r s ∧
        (diagSupportMatrix z *ᵥ x) ∈ portfolioSimplex N := by rfl

/-- Objective function `\eqref{eq:lower_primal_obj}` of the lower-level primal SDO problem. -/
noncomputable def lowerPrimalObj {N : ℕ} (μhat : Fin N → ℝ) (sigmaHat : Matrix (Fin N) (Fin N) ℝ)
    (κ₁ κ₂ γ : ℝ) (x : Fin N → ℝ) (P Q : Matrix (Fin N) (Fin N) ℝ)
    (p : Fin N → ℝ) (r s : ℝ) : ℝ :=
  misdoObj μhat sigmaHat κ₁ κ₂ γ x P Q p r s

lemma lowerPrimalObj_def {N : ℕ} (μhat : Fin N → ℝ) (sigmaHat : Matrix (Fin N) (Fin N) ℝ)
    (κ₁ κ₂ γ : ℝ) (x : Fin N → ℝ) (P Q : Matrix (Fin N) (Fin N) ℝ)
    (p : Fin N → ℝ) (r s : ℝ) :
    lowerPrimalObj μhat sigmaHat κ₁ κ₂ γ x P Q p r s =
      (1 / (2 * γ)) * (x ⬝ᵥ x) + innerDualObj μhat sigmaHat κ₁ κ₂ P Q p r s := by rfl

/-- Optimal value $f(z)$ of the lower-level primal SDO problem `\eqref{prob:lower_primal}`. -/
noncomputable def lowerPrimalVal {N L : ℕ} (μhat : Fin N → ℝ) (sigmaHat : Matrix (Fin N) (Fin N) ℝ)
    (κ₁ κ₂ γ : ℝ) (a b : Fin L → ℝ) (z : Fin N → ℝ) : ℝ :=
  sInf {v : ℝ | ∃ (x : Fin N → ℝ) (P Q : Matrix (Fin N) (Fin N) ℝ) (p q : Fin N → ℝ) (r s : ℝ),
    IsLowerPrimalFeasible μhat a b z x P Q p q r s ∧
      v = lowerPrimalObj μhat sigmaHat κ₁ κ₂ γ x P Q p r s}

lemma lowerPrimalVal_def {N L : ℕ} (μhat : Fin N → ℝ) (sigmaHat : Matrix (Fin N) (Fin N) ℝ)
    (κ₁ κ₂ γ : ℝ) (a b : Fin L → ℝ) (z : Fin N → ℝ) :
    lowerPrimalVal μhat sigmaHat κ₁ κ₂ γ a b z =
      sInf {v : ℝ | ∃ (x : Fin N → ℝ) (P Q : Matrix (Fin N) (Fin N) ℝ)
        (p q : Fin N → ℝ) (r s : ℝ),
        IsLowerPrimalFeasible μhat a b z x P Q p q r s ∧
          v = lowerPrimalObj μhat sigmaHat κ₁ κ₂ γ x P Q p r s} := by rfl

/-- Projecting `x` to `diagSupportMatrix z *ᵥ x` for binary `z` preserves lower-level primal
feasibility and does not increase `lowerPrimalObj` when `0 < γ` (justifying line 392 of the
paper). -/
theorem diagSupportMatrix_mulVec_lowerPrimal_le {N L : ℕ} {μhat : Fin N → ℝ}
    {sigmaHat : Matrix (Fin N) (Fin N) ℝ} {κ₁ κ₂ γ : ℝ} (hγ : 0 < γ) {a b : Fin L → ℝ}
    {z : Fin N → ℝ} (hz : Optimization.IsBinaryVec z) {x : Fin N → ℝ}
    {P Q : Matrix (Fin N) (Fin N) ℝ} {p q : Fin N → ℝ} {r s : ℝ}
    (hfeas : IsLowerPrimalFeasible μhat a b z x P Q p q r s) :
    IsLowerPrimalFeasible μhat a b z (diagSupportMatrix z *ᵥ x) P Q p q r s ∧
      lowerPrimalObj μhat sigmaHat κ₁ κ₂ γ (diagSupportMatrix z *ᵥ x) P Q p r s ≤
        lowerPrimalObj μhat sigmaHat κ₁ κ₂ γ x P Q p r s := by
  have hidemp : diagSupportMatrix z *ᵥ (diagSupportMatrix z *ᵥ x) = diagSupportMatrix z *ᵥ x := by
    ext n
    simp only [diagSupportMatrix_mulVec_apply]
    rcases hz n with h0 | h1
    · simp [h0]
    · simp [h1]
  refine ⟨?_, ?_⟩
  · rw [isLowerPrimalFeasible_iff, hidemp]
    exact ⟨hfeas.1, hfeas.2⟩
  · rw [lowerPrimalObj_def, lowerPrimalObj_def]
    have hc : 0 ≤ (1 / (2 * γ)) := by positivity
    refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ hc) _
    refine Finset.sum_le_sum fun n _ ↦ ?_
    rw [diagSupportMatrix_mulVec_apply]
    rcases hz n with h0 | h1
    · rw [h0, zero_mul, zero_mul]; exact mul_self_nonneg (x n)
    · rw [h1, one_mul]

end BilevelReformulation

/-! ### Lower-Level Dual Problem and Strong Duality (Theorem 1 / Appendix A) -/

section LowerLevelDuality

/-- Feasibility predicate for the dual lower-level SDO problem `\eqref{prob:lower_dual}`. -/
def IsLowerDualFeasible {N L : ℕ} (μhat : Fin N → ℝ) (sigmaHat : Matrix (Fin N) (Fin N) ℝ)
    (κ₁ κ₂ : ℝ) (a : Fin L → ℝ) (ω : Fin N → ℝ)
    (B : Fin L → Matrix (Fin N) (Fin N) ℝ) (β : Fin L → Fin N → ℝ)
    (η : Fin L → ℝ) (lam : Fin N → ℝ) (π : ℝ) : Prop :=
  (∀ ℓ : Fin L, (B ℓ).IsSymm) ∧
    (∀ n : Fin N, (∑ ℓ : Fin L, a ℓ • β ℓ) n + π ≤ ω n) ∧
    (∑ ℓ : Fin L, B ℓ =
      κ₂ • sigmaHat - Matrix.vecMulVec μhat μhat +
        Matrix.vecMulVec μhat (∑ ℓ : Fin L, β ℓ) +
        Matrix.vecMulVec (∑ ℓ : Fin L, β ℓ) μhat) ∧
    (∑ ℓ : Fin L, β ℓ = lam + μhat) ∧
    (1 - ∑ ℓ : Fin L, η ℓ = 0) ∧
    (∀ ℓ : Fin L,
      (Matrix.fromBlocks (B ℓ) (Matrix.replicateCol Unit (β ℓ))
        (Matrix.replicateRow Unit (β ℓ)) (Matrix.of fun (_ _ : Unit) ↦ η ℓ)).PosSemidef) ∧
    (Matrix.fromBlocks sigmaHat (Matrix.replicateCol Unit lam)
      (Matrix.replicateRow Unit lam) (Matrix.of fun (_ _ : Unit) ↦ κ₁)).PosSemidef

lemma isLowerDualFeasible_def {N L : ℕ} (μhat : Fin N → ℝ) (sigmaHat : Matrix (Fin N) (Fin N) ℝ)
    (κ₁ κ₂ : ℝ) (a : Fin L → ℝ) (ω : Fin N → ℝ)
    (B : Fin L → Matrix (Fin N) (Fin N) ℝ) (β : Fin L → Fin N → ℝ)
    (η : Fin L → ℝ) (lam : Fin N → ℝ) (π : ℝ) :
    IsLowerDualFeasible μhat sigmaHat κ₁ κ₂ a ω B β η lam π =
      ((∀ ℓ : Fin L, (B ℓ).IsSymm) ∧
        (∀ n : Fin N, (∑ ℓ : Fin L, a ℓ • β ℓ) n + π ≤ ω n) ∧
        (∑ ℓ : Fin L, B ℓ =
          κ₂ • sigmaHat - Matrix.vecMulVec μhat μhat +
            Matrix.vecMulVec μhat (∑ ℓ : Fin L, β ℓ) +
            Matrix.vecMulVec (∑ ℓ : Fin L, β ℓ) μhat) ∧
        (∑ ℓ : Fin L, β ℓ = lam + μhat) ∧
        (1 - ∑ ℓ : Fin L, η ℓ = 0) ∧
        (∀ ℓ : Fin L,
          (Matrix.fromBlocks (B ℓ) (Matrix.replicateCol Unit (β ℓ))
            (Matrix.replicateRow Unit (β ℓ)) (Matrix.of fun (_ _ : Unit) ↦ η ℓ)).PosSemidef) ∧
        (Matrix.fromBlocks sigmaHat (Matrix.replicateCol Unit lam)
          (Matrix.replicateRow Unit lam) (Matrix.of fun (_ _ : Unit) ↦ κ₁)).PosSemidef) := by rfl

@[simp, grind =] lemma isLowerDualFeasible_iff {N L : ℕ} {μhat : Fin N → ℝ}
    {sigmaHat : Matrix (Fin N) (Fin N) ℝ} {κ₁ κ₂ : ℝ} {a : Fin L → ℝ} {ω : Fin N → ℝ}
    {B : Fin L → Matrix (Fin N) (Fin N) ℝ} {β : Fin L → Fin N → ℝ}
    {η : Fin L → ℝ} {lam : Fin N → ℝ} {π : ℝ} :
    IsLowerDualFeasible μhat sigmaHat κ₁ κ₂ a ω B β η lam π ↔
      (∀ ℓ : Fin L, (B ℓ).IsSymm) ∧
        (∀ n : Fin N, (∑ ℓ : Fin L, a ℓ • β ℓ) n + π ≤ ω n) ∧
        (∑ ℓ : Fin L, B ℓ =
          κ₂ • sigmaHat - Matrix.vecMulVec μhat μhat +
            Matrix.vecMulVec μhat (∑ ℓ : Fin L, β ℓ) +
            Matrix.vecMulVec (∑ ℓ : Fin L, β ℓ) μhat) ∧
        (∑ ℓ : Fin L, β ℓ = lam + μhat) ∧
        (1 - ∑ ℓ : Fin L, η ℓ = 0) ∧
        (∀ ℓ : Fin L,
          (Matrix.fromBlocks (B ℓ) (Matrix.replicateCol Unit (β ℓ))
            (Matrix.replicateRow Unit (β ℓ)) (Matrix.of fun (_ _ : Unit) ↦ η ℓ)).PosSemidef) ∧
        (Matrix.fromBlocks sigmaHat (Matrix.replicateCol Unit lam)
          (Matrix.replicateRow Unit lam) (Matrix.of fun (_ _ : Unit) ↦ κ₁)).PosSemidef := by rfl

/-- Objective function `\eqref{eq:lower_dual_obj}` of the dual lower-level SDO problem. -/
noncomputable def lowerDualObj {N L : ℕ} (γ : ℝ) (b : Fin L → ℝ) (z ω : Fin N → ℝ)
    (η : Fin L → ℝ) (π : ℝ) : ℝ :=
  -((γ / 2) * (z ⬝ᵥ (ω * ω))) - (∑ ℓ : Fin L, η ℓ * b ℓ) + π

lemma lowerDualObj_def {N L : ℕ} (γ : ℝ) (b : Fin L → ℝ) (z ω : Fin N → ℝ)
    (η : Fin L → ℝ) (π : ℝ) :
    lowerDualObj γ b z ω η π =
      -((γ / 2) * (z ⬝ᵥ (ω * ω))) - (∑ ℓ : Fin L, η ℓ * b ℓ) + π := by rfl

/-- Optimal value of the dual lower-level SDO problem `\eqref{prob:lower_dual}` (also extending
$f(z)$ to real-valued $z \in [0, 1]^N$ per Section 3.1, line 422). -/
noncomputable def lowerDualVal {N L : ℕ} (μhat : Fin N → ℝ) (sigmaHat : Matrix (Fin N) (Fin N) ℝ)
    (κ₁ κ₂ γ : ℝ) (a b : Fin L → ℝ) (z : Fin N → ℝ) : ℝ :=
  sSup {v : ℝ | ∃ (ω : Fin N → ℝ) (B : Fin L → Matrix (Fin N) (Fin N) ℝ)
    (β : Fin L → Fin N → ℝ) (η : Fin L → ℝ) (lam : Fin N → ℝ) (π : ℝ),
    IsLowerDualFeasible μhat sigmaHat κ₁ κ₂ a ω B β η lam π ∧
      v = lowerDualObj γ b z ω η π}

lemma lowerDualVal_def {N L : ℕ} (μhat : Fin N → ℝ) (sigmaHat : Matrix (Fin N) (Fin N) ℝ)
    (κ₁ κ₂ γ : ℝ) (a b : Fin L → ℝ) (z : Fin N → ℝ) :
    lowerDualVal μhat sigmaHat κ₁ κ₂ γ a b z =
      sSup {v : ℝ | ∃ (ω : Fin N → ℝ) (B : Fin L → Matrix (Fin N) (Fin N) ℝ)
        (β : Fin L → Fin N → ℝ) (η : Fin L → ℝ) (lam : Fin N → ℝ) (π : ℝ),
        IsLowerDualFeasible μhat sigmaHat κ₁ κ₂ a ω B β η lam π ∧
          v = lowerDualObj γ b z ω η π} := by rfl

private lemma trace_vecMulVec_mul_right_of_isSymm {N : ℕ} (u v : Fin N → ℝ)
    {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q.IsSymm) :
    (Matrix.vecMulVec u v * Q).trace = u ⬝ᵥ (Q *ᵥ v) := by
  rw [trace_mul_eq_sum_of_isSymm _ hQ]
  simp only [Matrix.vecMulVec_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma trace_fromBlocks_arrow_dual_primal {N : ℕ} {B Q : Matrix (Fin N) (Fin N) ℝ}
    (hQ : Q.IsSymm) (β v : Fin N → ℝ) (η c : ℝ) :
    ((Matrix.fromBlocks B (Matrix.replicateCol Unit β) (Matrix.replicateRow Unit β)
        (Matrix.of fun (_ _ : Unit) ↦ η)) *
      (Matrix.fromBlocks Q (Matrix.replicateCol Unit v) (Matrix.replicateRow Unit v)
        (Matrix.of fun (_ _ : Unit) ↦ c))).trace =
      (B * Q).trace + 2 * (β ⬝ᵥ v) + η * c := by
  have hsym : (Matrix.fromBlocks Q (Matrix.replicateCol Unit v) (Matrix.replicateRow Unit v)
      (Matrix.of fun (_ _ : Unit) ↦ c)).IsSymm := by
    ext (i | ⟨⟩) (j | ⟨⟩)
    · exact hQ.apply i j
    · simp
    · simp
    · rfl
  rw [trace_mul_eq_sum_of_isSymm _ hsym]
  simp only [Fintype.sum_sum_type, Fintype.sum_unique, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
    Matrix.replicateCol_apply, Matrix.replicateRow_apply, Matrix.of_apply, dotProduct,
    Finset.sum_add_distrib]
  rw [trace_mul_eq_sum_of_isSymm _ hQ]
  have hcomm : ∑ i : Fin N, β i * v i = ∑ i : Fin N, v i * β i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  linarith [hcomm]

private abbrev arrowLMI {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ) (c : ℝ) :
    Matrix (Fin N ⊕ Unit) (Fin N ⊕ Unit) ℝ :=
  Matrix.fromBlocks Q (Matrix.replicateCol Unit v) (Matrix.replicateRow Unit v)
    (Matrix.of fun (_ _ : Unit) ↦ c)

private lemma lagrangian_identity {N L : ℕ} {μhat : Fin N → ℝ}
    {sigmaHat : Matrix (Fin N) (Fin N) ℝ} {κ₁ κ₂ γ : ℝ} (hγ : γ ≠ 0) {a b : Fin L → ℝ}
    {z x : Fin N → ℝ} (hz : Optimization.IsBinaryVec z)
    {P Q : Matrix (Fin N) (Fin N) ℝ} (hPsymm : P.IsSymm) (hQsymm : Q.IsSymm)
    {p q : Fin N → ℝ} (hp : p = -((1 / 2 : ℝ) • q) - Q *ᵥ μhat) {r s : ℝ}
    {ω : Fin N → ℝ} {B : Fin L → Matrix (Fin N) (Fin N) ℝ} {β : Fin L → Fin N → ℝ}
    {η : Fin L → ℝ} {lam : Fin N → ℝ} {π : ℝ}
    (hBeq : ∑ ℓ : Fin L, B ℓ =
      κ₂ • sigmaHat - Matrix.vecMulVec μhat μhat +
        Matrix.vecMulVec μhat (∑ ℓ : Fin L, β ℓ) +
        Matrix.vecMulVec (∑ ℓ : Fin L, β ℓ) μhat)
    (hβeq : ∑ ℓ : Fin L, β ℓ = lam + μhat)
    (hηeq : 1 - ∑ ℓ : Fin L, η ℓ = 0) :
    lowerPrimalObj μhat sigmaHat κ₁ κ₂ γ x P Q p r s - lowerDualObj γ b z ω η π =
      (∑ ℓ : Fin L,
        (arrowLMI (B ℓ) (β ℓ) (η ℓ) *
          arrowLMI Q ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • (a ℓ • (diagSupportMatrix z *ᵥ x)))
            (r + b ℓ)).trace) +
      (arrowLMI sigmaHat lam κ₁ * arrowLMI P p s).trace +
      π * ((∑ n : Fin N, (diagSupportMatrix z *ᵥ x) n) - 1) +
      (ω - ((∑ ℓ : Fin L, a ℓ • β ℓ) + fun _ ↦ π)) ⬝ᵥ (diagSupportMatrix z *ᵥ x) +
      (1 / (2 * γ)) * ((x - γ • (diagSupportMatrix z *ᵥ ω)) ⬝ᵥ
        (x - γ • (diagSupportMatrix z *ᵥ ω))) := by
  have hBtr : (∑ ℓ : Fin L, (B ℓ * Q).trace) =
      ((κ₂ • sigmaHat - Matrix.vecMulVec μhat μhat) * Q).trace +
        2 * (μhat ⬝ᵥ (Q *ᵥ (∑ ℓ : Fin L, β ℓ))) := by
    rw [← Matrix.trace_sum, ← Finset.sum_mul, hBeq, Matrix.add_mul, Matrix.add_mul,
      Matrix.trace_add, Matrix.trace_add,
      trace_vecMulVec_mul_right_of_isSymm μhat (∑ ℓ : Fin L, β ℓ) hQsymm,
      trace_vecMulVec_mul_right_of_isSymm (∑ ℓ : Fin L, β ℓ) μhat hQsymm]
    have hcomm : (∑ ℓ : Fin L, β ℓ) ⬝ᵥ (Q *ᵥ μhat) = μhat ⬝ᵥ (Q *ᵥ (∑ ℓ : Fin L, β ℓ)) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [hQsymm.apply i j]; ring
    linarith [hcomm]
  have hq_val : ∀ ℓ : Fin L,
      2 * (β ℓ ⬝ᵥ ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • (a ℓ • (diagSupportMatrix z *ᵥ x)))) =
        -2 * (β ℓ ⬝ᵥ p) - 2 * (β ℓ ⬝ᵥ (Q *ᵥ μhat)) +
          (a ℓ • β ℓ) ⬝ᵥ (diagSupportMatrix z *ᵥ x) := by
    intro ℓ
    have hq_eq : (1 / 2 : ℝ) • q = -p - Q *ᵥ μhat := by
      ext i
      have hi := congrFun hp i
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
      linarith
    rw [hq_eq]
    simp only [dotProduct, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
    calc 2 * ∑ i : Fin N,
            β ℓ i * (-p i - (Q *ᵥ μhat) i + 1 / 2 * (a ℓ * (diagSupportMatrix z *ᵥ x) i))
        = ∑ i : Fin N, 2 * (β ℓ i * (-p i - (Q *ᵥ μhat) i +
            1 / 2 * (a ℓ * (diagSupportMatrix z *ᵥ x) i))) := Finset.mul_sum _ _ _
      _ = ∑ i : Fin N, (-2 * (β ℓ i * p i) - 2 * (β ℓ i * (Q *ᵥ μhat) i) +
            a ℓ * β ℓ i * (diagSupportMatrix z *ᵥ x) i) :=
          Finset.sum_congr rfl fun i _ ↦ by ring
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hsum_L : (∑ ℓ : Fin L,
      (arrowLMI (B ℓ) (β ℓ) (η ℓ) *
        arrowLMI Q ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • (a ℓ • (diagSupportMatrix z *ᵥ x)))
          (r + b ℓ)).trace) =
      ((κ₂ • sigmaHat - Matrix.vecMulVec μhat μhat) * Q).trace + r - 2 * (μhat ⬝ᵥ p) -
        2 * (lam ⬝ᵥ p) + (∑ ℓ : Fin L, η ℓ * b ℓ) +
        ((∑ ℓ : Fin L, a ℓ • β ℓ) ⬝ᵥ (diagSupportMatrix z *ᵥ x)) := by
    simp_rw [arrowLMI, trace_fromBlocks_arrow_dual_primal hQsymm, hq_val]
    have h1 : (∑ ℓ : Fin L, ((B ℓ * Q).trace +
        (-2 * (β ℓ ⬝ᵥ p) - 2 * (β ℓ ⬝ᵥ (Q *ᵥ μhat)) +
          (a ℓ • β ℓ) ⬝ᵥ (diagSupportMatrix z *ᵥ x)) + η ℓ * (r + b ℓ))) =
        (∑ ℓ : Fin L, (B ℓ * Q).trace) - 2 * ((∑ ℓ : Fin L, β ℓ) ⬝ᵥ p) -
          2 * ((∑ ℓ : Fin L, β ℓ) ⬝ᵥ (Q *ᵥ μhat)) +
          ((∑ ℓ : Fin L, a ℓ • β ℓ) ⬝ᵥ (diagSupportMatrix z *ᵥ x)) +
          (∑ ℓ : Fin L, η ℓ) * r + (∑ ℓ : Fin L, η ℓ * b ℓ) := by
      have hβp : ∑ ℓ : Fin L, -2 * (β ℓ ⬝ᵥ p) = -2 * ((∑ ℓ : Fin L, β ℓ) ⬝ᵥ p) := by
        simp only [dotProduct, Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
      have hβQ : ∑ ℓ : Fin L, 2 * (β ℓ ⬝ᵥ (Q *ᵥ μhat)) =
          2 * ((∑ ℓ : Fin L, β ℓ) ⬝ᵥ (Q *ᵥ μhat)) := by
        simp only [dotProduct, Finset.sum_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
      have haβ : ∑ ℓ : Fin L, (a ℓ • β ℓ) ⬝ᵥ (diagSupportMatrix z *ᵥ x) =
          (∑ ℓ : Fin L, a ℓ • β ℓ) ⬝ᵥ (diagSupportMatrix z *ᵥ x) := by
        simp only [dotProduct, Finset.sum_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
      have hηr : ∑ ℓ : Fin L, η ℓ * (r + b ℓ) =
          (∑ ℓ : Fin L, η ℓ) * r + ∑ ℓ : Fin L, η ℓ * b ℓ := by
        simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, hβp, hβQ, haβ, hηr]
      ring
    rw [h1, hBtr, hβeq]
    have hη1 : ∑ ℓ : Fin L, η ℓ = 1 := by linarith
    have hdot_add1 : (lam + μhat) ⬝ᵥ p = lam ⬝ᵥ p + μhat ⬝ᵥ p := by
      simp only [dotProduct, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    have hdot_add2 : (lam + μhat) ⬝ᵥ (Q *ᵥ μhat) =
        lam ⬝ᵥ (Q *ᵥ μhat) + μhat ⬝ᵥ (Q *ᵥ μhat) := by
      simp only [dotProduct, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    have hcomm2 : (lam + μhat) ⬝ᵥ (Q *ᵥ μhat) = μhat ⬝ᵥ (Q *ᵥ (lam + μhat)) := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [hQsymm.apply i j]; ring
    rw [hη1, one_mul, hdot_add1, ← hcomm2, hdot_add2]
    ring
  have hP_tr : (arrowLMI sigmaHat lam κ₁ * arrowLMI P p s).trace =
      (sigmaHat * P).trace + 2 * (lam ⬝ᵥ p) + κ₁ * s :=
    trace_fromBlocks_arrow_dual_primal hPsymm lam p κ₁ s
  have hquad_x :
      (1 / (2 * γ)) * (x ⬝ᵥ x) + (γ / 2) * (z ⬝ᵥ (ω * ω)) =
        ω ⬝ᵥ (diagSupportMatrix z *ᵥ x) +
          (1 / (2 * γ)) * ((x - γ • (diagSupportMatrix z *ᵥ ω)) ⬝ᵥ
            (x - γ • (diagSupportMatrix z *ᵥ ω))) := by
    simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul,
      diagSupportMatrix_mulVec_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rcases hz n with h0 | h1
    · rw [h0]; field_simp [hγ]; ring
    · rw [h1]; field_simp [hγ]; ring
  have hlin_x :
      π * ((∑ n : Fin N, (diagSupportMatrix z *ᵥ x) n) - 1) +
        (ω - ((∑ ℓ : Fin L, a ℓ • β ℓ) + fun _ ↦ π)) ⬝ᵥ (diagSupportMatrix z *ᵥ x) =
        ω ⬝ᵥ (diagSupportMatrix z *ᵥ x) -
          ((∑ ℓ : Fin L, a ℓ • β ℓ) ⬝ᵥ (diagSupportMatrix z *ᵥ x)) - π := by
    simp only [dotProduct, Pi.sub_apply, Pi.add_apply, sub_mul, add_mul,
      Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rw [lowerPrimalObj_def, innerDualObj_def, lowerDualObj_def, hsum_L, hP_tr]
  linarith [hquad_x, hlin_x]

/-- **Theorem 1 (Weak Duality)**: for any binary `z` (`Optimization.IsBinaryVec z`) and `0 < γ`,
every feasible objective value of `\eqref{prob:lower_dual}` is at most every feasible objective
value of `\eqref{prob:lower_primal}`. -/
theorem lowerDualObj_le_lowerPrimalObj {N L : ℕ} {μhat : Fin N → ℝ}
    {sigmaHat : Matrix (Fin N) (Fin N) ℝ} {κ₁ κ₂ γ : ℝ} (hγ : 0 < γ) {a b : Fin L → ℝ}
    {z : Fin N → ℝ} (hz : Optimization.IsBinaryVec z) {x : Fin N → ℝ}
    {P Q : Matrix (Fin N) (Fin N) ℝ} {p q : Fin N → ℝ} {r s : ℝ}
    (hPrimal : IsLowerPrimalFeasible μhat a b z x P Q p q r s)
    {ω : Fin N → ℝ} {B : Fin L → Matrix (Fin N) (Fin N) ℝ} {β : Fin L → Fin N → ℝ}
    {η : Fin L → ℝ} {lam : Fin N → ℝ} {π : ℝ}
    (hDual : IsLowerDualFeasible μhat sigmaHat κ₁ κ₂ a ω B β η lam π) :
    lowerDualObj γ b z ω η π ≤ lowerPrimalObj μhat sigmaHat κ₁ κ₂ γ x P Q p r s := by
  rcases hPrimal with ⟨⟨hPsymm, hQsymm, hp, hLMI_L, hLMI_P⟩, hxSimp⟩
  rcases hDual with ⟨_, hω, hBeq, hβeq, hηeq, hLMI_B, hLMI_Sig⟩
  have hid := lagrangian_identity (κ₁ := κ₁) (a := a) (b := b) (x := x) (r := r) (s := s)
    (ω := ω) (π := π) hγ.ne' hz hPsymm hQsymm hp hBeq hβeq hηeq
  have h1 : 0 ≤ ∑ ℓ : Fin L,
      (arrowLMI (B ℓ) (β ℓ) (η ℓ) *
        arrowLMI Q ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • (a ℓ • (diagSupportMatrix z *ᵥ x)))
          (r + b ℓ)).trace :=
    Finset.sum_nonneg fun ℓ _ ↦ (hLMI_B ℓ).trace_mul_nonneg (hLMI_L ℓ)
  have h2 : 0 ≤ (arrowLMI sigmaHat lam κ₁ * arrowLMI P p s).trace :=
    hLMI_Sig.trace_mul_nonneg hLMI_P
  have h3 : π * ((∑ n : Fin N, (diagSupportMatrix z *ᵥ x) n) - 1) = 0 := by
    rw [(mem_portfolioSimplex_iff.mp hxSimp).1, sub_self, mul_zero]
  have h4 : 0 ≤ (ω - ((∑ ℓ : Fin L, a ℓ • β ℓ) + fun _ ↦ π)) ⬝ᵥ (diagSupportMatrix z *ᵥ x) := by
    refine Finset.sum_nonneg fun n _ ↦ mul_nonneg ?_ ((mem_portfolioSimplex_iff.mp hxSimp).2 n)
    simp only [Pi.sub_apply, Pi.add_apply, sub_nonneg]
    exact hω n
  have h5 : 0 ≤ (1 / (2 * γ)) * ((x - γ • (diagSupportMatrix z *ᵥ ω)) ⬝ᵥ
      (x - γ • (diagSupportMatrix z *ᵥ ω))) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ ↦ mul_self_nonneg _)
  linarith

private lemma arrow_quad_expand {N : ℕ} (Q : Matrix (Fin N) (Fin N) ℝ) (v : Fin N → ℝ)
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

private lemma arrow_one_posDef {N : ℕ} (v : Fin N → ℝ) {c : ℝ} (hc : v ⬝ᵥ v < c) :
    (Matrix.fromBlocks (1 : Matrix (Fin N) (Fin N) ℝ) (Matrix.replicateCol Unit v)
      (Matrix.replicateRow Unit v) (Matrix.of fun (_ _ : Unit) ↦ c)).PosDef := by
  have hSymm : (Matrix.fromBlocks (1 : Matrix (Fin N) (Fin N) ℝ) (Matrix.replicateCol Unit v)
      (Matrix.replicateRow Unit v) (Matrix.of fun (_ _ : Unit) ↦ c)).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm]
    ext (i | ⟨⟩) (j | ⟨⟩)
    · exact Matrix.isSymm_one.apply i j
    · simp
    · simp
    · rfl
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hSymm fun w hw ↦ ?_
  rw [arrow_quad_expand]
  let ξ : Fin N → ℝ := fun i ↦ w (Sum.inl i)
  let t : ℝ := w (Sum.inr ())
  change 0 < ξ ⬝ᵥ ((1 : Matrix (Fin N) (Fin N) ℝ) *ᵥ ξ) + 2 * t * (v ⬝ᵥ ξ) + c * t ^ 2
  rw [Matrix.one_mulVec]
  have hexp : ξ ⬝ᵥ ξ + 2 * t * (v ⬝ᵥ ξ) + c * t ^ 2 =
      (ξ + t • v) ⬝ᵥ (ξ + t • v) + (c - v ⬝ᵥ v) * t ^ 2 := by
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc (∑ i : Fin N, ξ i * ξ i) + 2 * t * (∑ i : Fin N, v i * ξ i) + c * t ^ 2
        = (∑ i : Fin N, (ξ i * ξ i + (2 * t) * (v i * ξ i) + t ^ 2 * (v i * v i))) +
            (c - ∑ i : Fin N, v i * v i) * t ^ 2 := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      _ = (∑ i : Fin N, (ξ i + t * v i) * (ξ i + t * v i)) +
            (c - ∑ i : Fin N, v i * v i) * t ^ 2 := by
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hexp]
  rcases eq_or_ne t 0 with ht0 | htne
  · have hξ0 : ξ ≠ 0 := fun h0 ↦ hw (funext fun x ↦ by
      rcases x with i | ⟨⟩
      · exact congrFun h0 i
      · exact ht0)
    rw [ht0, zero_smul, add_zero, sq, mul_zero, mul_zero, add_zero]
    simpa only [star_trivial, Matrix.one_mulVec] using Matrix.PosDef.one.dotProduct_mulVec_pos hξ0
  · have hnonneg : 0 ≤ (ξ + t • v) ⬝ᵥ (ξ + t • v) :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    have hpos2 : 0 < (c - v ⬝ᵥ v) * t ^ 2 :=
      mul_pos (sub_pos.mpr hc) (sq_pos_of_ne_zero htne)
    linarith

/-- Strict primal Slater feasibility of `\eqref{prob:lower_primal}` (Appendix A, lines 1118–1133)
for every `z ∈ binaryCardSet N k` with `1 ≤ k`, using the uniform active-support portfolio
`x = k⁻¹ • z`. -/
theorem exists_lowerPrimal_slater {N L k : ℕ} [NeZero L] (hk : 1 ≤ k) (μhat : Fin N → ℝ)
    (a b : Fin L → ℝ) {z : Fin N → ℝ} (hz : z ∈ binaryCardSet N k) :
    ∃ (P Q : Matrix (Fin N) (Fin N) ℝ) (p q : Fin N → ℝ) (r s : ℝ),
      IsLowerPrimalFeasible μhat a b z ((k : ℝ)⁻¹ • z) P Q p q r s ∧
        (∀ ℓ : Fin L,
          (Matrix.fromBlocks Q
            (Matrix.replicateCol Unit ((1 / 2 : ℝ) • q +
              (1 / 2 : ℝ) • (a ℓ • (diagSupportMatrix z *ᵥ ((k : ℝ)⁻¹ • z)))))
            (Matrix.replicateRow Unit ((1 / 2 : ℝ) • q +
              (1 / 2 : ℝ) • (a ℓ • (diagSupportMatrix z *ᵥ ((k : ℝ)⁻¹ • z)))))
            (Matrix.of fun (_ _ : Unit) ↦ r + b ℓ)).PosDef) ∧
        (Matrix.fromBlocks P (Matrix.replicateCol Unit p) (Matrix.replicateRow Unit p)
          (Matrix.of fun (_ _ : Unit) ↦ s)).PosDef := by
  let x : Fin N → ℝ := (k : ℝ)⁻¹ • z
  have hZx : diagSupportMatrix z *ᵥ x = x := by
    ext n
    simp only [diagSupportMatrix_mulVec_apply, x, Pi.smul_apply, smul_eq_mul]
    rcases hz.1 n with h0 | h1
    · simp [h0]
    · simp [h1]
  have hxSimp : x ∈ portfolioSimplex N := by
    rw [mem_portfolioSimplex_iff]
    have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    refine ⟨?_, fun n ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg k)) ?_⟩
    · simp only [x, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hz.2, inv_mul_cancel₀ hk_ne]
    · rcases hz.1 n with h0 | h1
      · linarith
      · linarith
  let v : Fin L → Fin N → ℝ := fun ℓ ↦ (1 / 2 : ℝ) • (a ℓ • x)
  let c₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun ℓ : Fin L ↦ (v ℓ ⬝ᵥ v ℓ) - b ℓ
  let Q : Matrix (Fin N) (Fin N) ℝ := 1
  let P : Matrix (Fin N) (Fin N) ℝ := 1
  let q : Fin N → ℝ := 0
  let p : Fin N → ℝ := -(Q *ᵥ μhat)
  let r : ℝ := max 0 c₀ + 1
  let s : ℝ := μhat ⬝ᵥ μhat + 1
  have hLMI_L : ∀ ℓ : Fin L,
      (Matrix.fromBlocks Q
        (Matrix.replicateCol Unit
          ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • (a ℓ • (diagSupportMatrix z *ᵥ x))))
        (Matrix.replicateRow Unit
          ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • (a ℓ • (diagSupportMatrix z *ᵥ x))))
        (Matrix.of fun (_ _ : Unit) ↦ r + b ℓ)).PosDef := by
    intro ℓ
    rw [hZx, show (1 / 2 : ℝ) • q + (1 / 2 : ℝ) • (a ℓ • x) = v ℓ by simp [q, v]]
    refine arrow_one_posDef (v ℓ) ?_
    have hle : v ℓ ⬝ᵥ v ℓ - b ℓ ≤ c₀ :=
      Finset.le_sup' (fun ℓ' : Fin L ↦ (v ℓ' ⬝ᵥ v ℓ') - b ℓ') (Finset.mem_univ ℓ)
    have hc_le : c₀ ≤ max 0 c₀ := le_max_right 0 c₀
    dsimp [r]; linarith
  have hLMI_P : (Matrix.fromBlocks P (Matrix.replicateCol Unit p) (Matrix.replicateRow Unit p)
      (Matrix.of fun (_ _ : Unit) ↦ s)).PosDef := by
    refine arrow_one_posDef p ?_
    have hp_dot : p ⬝ᵥ p = μhat ⬝ᵥ μhat := by
      simp only [p, Q, Matrix.one_mulVec, dotProduct, Pi.neg_apply, neg_mul_neg]
    dsimp [s]; linarith
  have hZxSimp : diagSupportMatrix z *ᵥ x ∈ portfolioSimplex N := by rwa [hZx]
  exact ⟨P, Q, p, q, r, s,
    ⟨⟨Matrix.isSymm_one, Matrix.isSymm_one, by simp [p, q],
      fun ℓ ↦ (hLMI_L ℓ).posSemidef, hLMI_P.posSemidef⟩, hZxSimp⟩,
    hLMI_L, hLMI_P⟩

/-- Strict dual Slater feasibility of `\eqref{prob:lower_dual}` (Appendix A, lines 1135–1164)
under Assumption 1 (`0 < κ₁`, `sigmaHat.PosDef`) and `0 < κ₂`. -/
theorem exists_lowerDual_slater {N L : ℕ} [NeZero L] (μhat : Fin N → ℝ)
    {sigmaHat : Matrix (Fin N) (Fin N) ℝ} (hSigma : sigmaHat.PosDef)
    {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (a : Fin L → ℝ) :
    ∃ (ω : Fin N → ℝ) (B : Fin L → Matrix (Fin N) (Fin N) ℝ)
      (β : Fin L → Fin N → ℝ) (η : Fin L → ℝ) (lam : Fin N → ℝ) (π : ℝ),
      IsLowerDualFeasible μhat sigmaHat κ₁ κ₂ a ω B β η lam π ∧
        (∀ n : Fin N, (∑ ℓ : Fin L, a ℓ • β ℓ) n + π < ω n) ∧
        (∀ ℓ : Fin L,
          (Matrix.fromBlocks (B ℓ) (Matrix.replicateCol Unit (β ℓ))
            (Matrix.replicateRow Unit (β ℓ)) (Matrix.of fun (_ _ : Unit) ↦ η ℓ)).PosDef) ∧
        (Matrix.fromBlocks sigmaHat (Matrix.replicateCol Unit lam)
          (Matrix.replicateRow Unit lam) (Matrix.of fun (_ _ : Unit) ↦ κ₁)).PosDef := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (NeZero.pos L)
  have hL_ne : (L : ℝ) ≠ 0 := hL_pos.ne'
  let B : Fin L → Matrix (Fin N) (Fin N) ℝ :=
    fun _ ↦ (L : ℝ)⁻¹ • (κ₂ • sigmaHat + Matrix.vecMulVec μhat μhat)
  let β : Fin L → Fin N → ℝ := fun _ ↦ (L : ℝ)⁻¹ • μhat
  let η : Fin L → ℝ := fun _ ↦ (L : ℝ)⁻¹
  let lam : Fin N → ℝ := 0
  let π : ℝ := 0
  let ω : Fin N → ℝ := fun n ↦ (∑ ℓ : Fin L, a ℓ • β ℓ) n + π + 1
  have hSigmaSymm : sigmaHat.IsSymm := Matrix.isHermitian_iff_isSymm.mp hSigma.isHermitian
  have hBsymm : ∀ ℓ : Fin L, (B ℓ).IsSymm := by
    intro ℓ
    ext i j
    simp only [B, Matrix.transpose_apply, Matrix.smul_apply, Matrix.add_apply,
      Matrix.vecMulVec_apply, smul_eq_mul]
    rw [hSigmaSymm.apply i j, mul_comm (μhat j) (μhat i)]
  have hBeq : ∑ ℓ : Fin L, B ℓ =
      κ₂ • sigmaHat - Matrix.vecMulVec μhat μhat +
        Matrix.vecMulVec μhat (∑ ℓ : Fin L, β ℓ) +
        Matrix.vecMulVec (∑ ℓ : Fin L, β ℓ) μhat := by
    have hsumβ : ∑ ℓ : Fin L, β ℓ = μhat := by
      ext n
      simp only [β, Finset.sum_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Pi.smul_apply, smul_eq_mul]
      field_simp [hL_ne]
    rw [hsumβ]
    ext i j
    simp only [B, Matrix.sum_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    field_simp [hL_ne]
    ring
  have hβeq : ∑ ℓ : Fin L, β ℓ = lam + μhat := by
    ext n
    simp only [β, lam, Finset.sum_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Pi.smul_apply, Pi.add_apply, Pi.zero_apply, zero_add, smul_eq_mul]
    field_simp [hL_ne]
  have hηeq : 1 - ∑ ℓ : Fin L, η ℓ = 0 := by
    simp only [η, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hL_ne]
    ring
  have hLMI_B : ∀ ℓ : Fin L,
      (Matrix.fromBlocks (B ℓ) (Matrix.replicateCol Unit (β ℓ))
        (Matrix.replicateRow Unit (β ℓ)) (Matrix.of fun (_ _ : Unit) ↦ η ℓ)).PosDef := by
    intro ℓ
    have hSymm : (Matrix.fromBlocks (B ℓ) (Matrix.replicateCol Unit (β ℓ))
        (Matrix.replicateRow Unit (β ℓ)) (Matrix.of fun (_ _ : Unit) ↦ η ℓ)).IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm]
      ext (i | ⟨⟩) (j | ⟨⟩)
      · exact (hBsymm ℓ).apply i j
      · simp
      · simp
      · rfl
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hSymm fun w hw ↦ ?_
    rw [arrow_quad_expand]
    let u : Fin N → ℝ := fun i ↦ w (Sum.inl i)
    let t : ℝ := w (Sum.inr ())
    change 0 < u ⬝ᵥ (B ℓ *ᵥ u) + 2 * t * (β ℓ ⬝ᵥ u) + η ℓ * t ^ 2
    have hBu : u ⬝ᵥ (B ℓ *ᵥ u) =
        (L : ℝ)⁻¹ * (κ₂ * (u ⬝ᵥ (sigmaHat *ᵥ u)) + (μhat ⬝ᵥ u) ^ 2) := by
      simp only [B, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
        dotProduct_smul, dotProduct_add, smul_eq_mul]
      have hv : u ⬝ᵥ (Matrix.vecMulVec μhat μhat *ᵥ u) = (μhat ⬝ᵥ u) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hv]
    have hβu : β ℓ ⬝ᵥ u = (L : ℝ)⁻¹ * (μhat ⬝ᵥ u) := by
      simp [β, smul_dotProduct]
    have hexp : u ⬝ᵥ (B ℓ *ᵥ u) + 2 * t * (β ℓ ⬝ᵥ u) + η ℓ * t ^ 2 =
        (L : ℝ)⁻¹ * (κ₂ * (u ⬝ᵥ (sigmaHat *ᵥ u)) + ((μhat ⬝ᵥ u) + t) ^ 2) := by
      rw [hBu, hβu]
      dsimp [η]
      ring
    rw [hexp]
    refine mul_pos (inv_pos.mpr hL_pos) ?_
    by_cases hu : u = 0
    · have ht0 : t ≠ 0 := fun h0 ↦ hw (funext fun x ↦ by
        rcases x with i | ⟨⟩
        · exact congrFun hu i
        · exact h0)
      rw [hu, Matrix.mulVec_zero, dotProduct_zero, dotProduct_zero, mul_zero, zero_add, zero_add]
      exact sq_pos_of_ne_zero ht0
    · have hp : 0 < u ⬝ᵥ (sigmaHat *ᵥ u) := by
        simpa only [star_trivial] using hSigma.dotProduct_mulVec_pos hu
      nlinarith [mul_pos hκ₂ hp, sq_nonneg ((μhat ⬝ᵥ u) + t)]
  have hLMI_Sig : (Matrix.fromBlocks sigmaHat (Matrix.replicateCol Unit lam)
      (Matrix.replicateRow Unit lam) (Matrix.of fun (_ _ : Unit) ↦ κ₁)).PosDef := by
    have hSymm : (Matrix.fromBlocks sigmaHat (Matrix.replicateCol Unit lam)
        (Matrix.replicateRow Unit lam) (Matrix.of fun (_ _ : Unit) ↦ κ₁)).IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm]
      ext (i | ⟨⟩) (j | ⟨⟩)
      · exact hSigmaSymm.apply i j
      · simp [lam]
      · simp [lam]
      · rfl
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hSymm fun w hw ↦ ?_
    rw [arrow_quad_expand]
    let u : Fin N → ℝ := fun i ↦ w (Sum.inl i)
    let t : ℝ := w (Sum.inr ())
    change 0 < u ⬝ᵥ (sigmaHat *ᵥ u) + 2 * t * (lam ⬝ᵥ u) + κ₁ * t ^ 2
    have h0 : lam ⬝ᵥ u = 0 := by simp [lam]
    rw [h0, mul_zero, add_zero]
    by_cases hu : u = 0
    · have ht0 : t ≠ 0 := fun h0 ↦ hw (funext fun x ↦ by
        rcases x with i | ⟨⟩
        · exact congrFun hu i
        · exact h0)
      rw [hu, Matrix.mulVec_zero, dotProduct_zero, zero_add]
      exact mul_pos hκ₁ (sq_pos_of_ne_zero ht0)
    · have hp : 0 < u ⬝ᵥ (sigmaHat *ᵥ u) := by
        simpa only [star_trivial] using hSigma.dotProduct_mulVec_pos hu
      nlinarith [mul_nonneg hκ₁.le (sq_nonneg t)]
  refine ⟨ω, B, β, η, lam, π,
    ⟨hBsymm, fun n ↦ by dsimp [ω]; linarith, hBeq, hβeq, hηeq,
      fun ℓ ↦ (hLMI_B ℓ).posSemidef, hLMI_Sig.posSemidef⟩,
    fun n ↦ by dsimp [ω]; linarith, hLMI_B, hLMI_Sig⟩

/-- Symmetric arrow-block matrix formed by border-augmenting `Q : Matrix.SymmFrobenius (Fin N)`
with off-diagonal column/row vector `v : Fin N → ℝ` and diagonal scalar `c : ℝ`. -/
noncomputable def blockArrowSymm {N : ℕ} (Q : Matrix.SymmFrobenius (Fin N))
    (v : Fin N → ℝ) (c : ℝ) : Matrix.SymmFrobenius (Fin N ⊕ Unit) :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.fromBlocks Q.toMatrix (Matrix.replicateCol Unit v)
      (Matrix.replicateRow Unit v) (Matrix.of fun (_ _ : Unit) ↦ c))
    (by
      ext (i | ⟨⟩) (j | ⟨⟩)
      · exact Q.isSymm_toMatrix.apply i j
      · simp
      · simp
      · rfl)

lemma toMatrix_blockArrowSymm {N : ℕ} (Q : Matrix.SymmFrobenius (Fin N))
    (v : Fin N → ℝ) (c : ℝ) :
    (blockArrowSymm Q v c).toMatrix =
      Matrix.fromBlocks Q.toMatrix (Matrix.replicateCol Unit v)
        (Matrix.replicateRow Unit v) (Matrix.of fun (_ _ : Unit) ↦ c) :=
  Matrix.SymmFrobenius.toMatrix_ofIsSymm _ _

lemma blockArrowSymm_inner {N : ℕ} (M : Matrix.SymmFrobenius (Fin N ⊕ Unit))
    (Q : Matrix.SymmFrobenius (Fin N)) (v : Fin N → ℝ) (c : ℝ) :
    inner ℝ M (blockArrowSymm Q v c) =
      ((M.toMatrix.submatrix Sum.inl Sum.inl) * Q.toMatrix).trace +
        2 * ((fun i ↦ M.toMatrix (Sum.inl i) (Sum.inr ())) ⬝ᵥ v) +
        M.toMatrix (Sum.inr ()) (Sum.inr ()) * c := by
  have hdecomp : M.toMatrix =
      Matrix.fromBlocks (M.toMatrix.submatrix Sum.inl Sum.inl)
        (Matrix.replicateCol Unit (fun i ↦ M.toMatrix (Sum.inl i) (Sum.inr ())))
        (Matrix.replicateRow Unit (fun i ↦ M.toMatrix (Sum.inl i) (Sum.inr ())))
        (Matrix.of fun (_ _ : Unit) ↦ M.toMatrix (Sum.inr ()) (Sum.inr ())) := by
    ext (i | ⟨⟩) (j | ⟨⟩)
    · rfl
    · rfl
    · simpa using (M.isSymm_toMatrix.apply (Sum.inl j) (Sum.inr ()))
    · rfl
  rw [Matrix.SymmFrobenius.inner_eq_trace_mul, toMatrix_blockArrowSymm]
  conv_lhs => rw [hdecomp]
  exact trace_fromBlocks_arrow_dual_primal Q.isSymm_toMatrix _ v _ c

lemma blockArrowSymm_comb {N : ℕ} (Q₁ Q₂ : Matrix.SymmFrobenius (Fin N))
    (v₁ v₂ : Fin N → ℝ) (c₁ c₂ u v : ℝ) :
    blockArrowSymm (u • Q₁ + v • Q₂) (u • v₁ + v • v₂) (u * c₁ + v * c₂) =
      u • blockArrowSymm Q₁ v₁ c₁ + v • blockArrowSymm Q₂ v₂ c₂ := by
  apply Matrix.SymmFrobenius.ext
  rintro (i | ⟨⟩) (j | ⟨⟩)
  · simp [toMatrix_blockArrowSymm, map_add, map_smul]
  · simp [toMatrix_blockArrowSymm, map_add, map_smul]
  · simp [toMatrix_blockArrowSymm, map_add, map_smul]
  · simp [toMatrix_blockArrowSymm, map_add, map_smul]

/-- Finite-dimensional Hilbert product space used for hyperplane separation in strong SDO
duality. -/
abbrev SepSpace (N L : ℕ) : Type :=
  WithLp 2 (EuclideanSpace ℝ (Fin N) × WithLp 2
    (PiLp 2 (fun _ : Fin L ↦ Matrix.SymmFrobenius (Fin N ⊕ Unit)) × WithLp 2
      (Matrix.SymmFrobenius (Fin N ⊕ Unit) × WithLp 2
        (EuclideanSpace ℝ (Fin N) × WithLp 2 (ℝ × ℝ)))))

/-- Canonical embedding of constraint residual tuples into `SepSpace N L`. -/
noncomputable def sepPack {N L : ℕ} (vα : Fin N → ℝ)
    (vL : Fin L → Matrix.SymmFrobenius (Fin N ⊕ Unit))
    (vP : Matrix.SymmFrobenius (Fin N ⊕ Unit)) (vρ : Fin N → ℝ) (vπ vγ : ℝ) : SepSpace N L :=
  WithLp.toLp 2 (WithLp.toLp 2 vα, WithLp.toLp 2
    (WithLp.toLp 2 vL, WithLp.toLp 2
      (vP, WithLp.toLp 2 (WithLp.toLp 2 vρ, WithLp.toLp 2 (vπ, vγ)))))

lemma inner_sepPack {N L : ℕ} (α₀ vα : Fin N → ℝ)
    (M₀ vL : Fin L → Matrix.SymmFrobenius (Fin N ⊕ Unit))
    (MP₀ vP : Matrix.SymmFrobenius (Fin N ⊕ Unit)) (ρ₀ vρ : Fin N → ℝ)
    (π₀ vπ γ₀ vγ : ℝ) :
    inner ℝ (sepPack α₀ M₀ MP₀ ρ₀ π₀ γ₀) (sepPack vα vL vP vρ vπ vγ) =
      (α₀ ⬝ᵥ vα) + (∑ ℓ : Fin L, inner ℝ (M₀ ℓ) (vL ℓ)) + inner ℝ MP₀ vP +
        (ρ₀ ⬝ᵥ vρ) + π₀ * vπ + γ₀ * vγ := by
  have h1 : inner ℝ (WithLp.toLp 2 (π₀, γ₀)) (WithLp.toLp 2 (vπ, vγ)) = π₀ * vπ + γ₀ * vγ := by
    rw [WithLp.prod_inner_apply]; simp [RCLike.inner_apply, mul_comm]
  have h2 : inner ℝ (WithLp.toLp 2 (WithLp.toLp 2 ρ₀, WithLp.toLp 2 (π₀, γ₀)))
      (WithLp.toLp 2 (WithLp.toLp 2 vρ, WithLp.toLp 2 (vπ, vγ))) =
      (ρ₀ ⬝ᵥ vρ) + (π₀ * vπ + γ₀ * vγ) := by
    rw [WithLp.prod_inner_apply, h1, PiLp.inner_apply]
    congr 1
    simp only [RCLike.inner_apply, conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have h3 : inner ℝ (WithLp.toLp 2 (MP₀, WithLp.toLp 2 (WithLp.toLp 2 ρ₀, WithLp.toLp 2 (π₀, γ₀))))
      (WithLp.toLp 2 (vP, WithLp.toLp 2 (WithLp.toLp 2 vρ, WithLp.toLp 2 (vπ, vγ)))) =
      inner ℝ MP₀ vP + ((ρ₀ ⬝ᵥ vρ) + (π₀ * vπ + γ₀ * vγ)) := by
    rw [WithLp.prod_inner_apply, h2]
  have h4 : inner ℝ
      (WithLp.toLp 2 (WithLp.toLp 2 M₀, WithLp.toLp 2
        (MP₀, WithLp.toLp 2 (WithLp.toLp 2 ρ₀, WithLp.toLp 2 (π₀, γ₀)))))
      (WithLp.toLp 2 (WithLp.toLp 2 vL, WithLp.toLp 2
        (vP, WithLp.toLp 2 (WithLp.toLp 2 vρ, WithLp.toLp 2 (vπ, vγ))))) =
      (∑ ℓ : Fin L, inner ℝ (M₀ ℓ) (vL ℓ)) +
        (inner ℝ MP₀ vP + ((ρ₀ ⬝ᵥ vρ) + (π₀ * vπ + γ₀ * vγ))) := by
    rw [WithLp.prod_inner_apply, h3, PiLp.inner_apply]
  rw [sepPack, sepPack, WithLp.prod_inner_apply, h4, PiLp.inner_apply]
  have hdot : (∑ i : Fin N, inner ℝ (α₀ i) (vα i)) = α₀ ⬝ᵥ vα := by
    simp only [RCLike.inner_apply, conj_trivial, dotProduct]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hdot]
  ring

lemma sepPack_add_smul {N L : ℕ} (u v : ℝ) (α₁ α₂ : Fin N → ℝ)
    (L₁ L₂ : Fin L → Matrix.SymmFrobenius (Fin N ⊕ Unit))
    (P₁ P₂ : Matrix.SymmFrobenius (Fin N ⊕ Unit)) (ρ₁ ρ₂ : Fin N → ℝ)
    (π₁ π₂ γ₁ γ₂ : ℝ) :
    u • sepPack α₁ L₁ P₁ ρ₁ π₁ γ₁ + v • sepPack α₂ L₂ P₂ ρ₂ π₂ γ₂ =
      sepPack (u • α₁ + v • α₂) (fun ℓ ↦ u • L₁ ℓ + v • L₂ ℓ) (u • P₁ + v • P₂)
        (u • ρ₁ + v • ρ₂) (u * π₁ + v * π₂) (u * γ₁ + v * γ₂) := by
  apply (WithLp.equiv 2 _).injective
  refine Prod.ext (by ext i; simp [sepPack]) ((WithLp.equiv 2 _).injective (Prod.ext
    (by ext ℓ; simp [sepPack]) ((WithLp.equiv 2 _).injective (Prod.ext (by simp [sepPack])
      ((WithLp.equiv 2 _).injective (Prod.ext (by ext i; simp [sepPack])
        ((WithLp.equiv 2 _).injective (Prod.ext (by simp [sepPack, smul_eq_mul])
          (by simp [sepPack, smul_eq_mul])))))))))

lemma sepPack_eq_zero_iff {N L : ℕ} {α₀ : Fin N → ℝ}
    {M₀ : Fin L → Matrix.SymmFrobenius (Fin N ⊕ Unit)}
    {MP₀ : Matrix.SymmFrobenius (Fin N ⊕ Unit)} {ρ₀ : Fin N → ℝ} {π₀ γ₀ : ℝ} :
    sepPack α₀ M₀ MP₀ ρ₀ π₀ γ₀ = 0 ↔
      α₀ = 0 ∧ M₀ = 0 ∧ MP₀ = 0 ∧ ρ₀ = 0 ∧ π₀ = 0 ∧ γ₀ = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact congrArg (fun w : SepSpace N L ↦ w.fst.ofLp) h
    · exact congrArg (fun w : SepSpace N L ↦ w.snd.fst.ofLp) h
    · exact congrArg (fun w : SepSpace N L ↦ w.snd.snd.fst) h
    · exact congrArg (fun w : SepSpace N L ↦ w.snd.snd.snd.fst.ofLp) h
    · exact congrArg (fun w : SepSpace N L ↦ w.snd.snd.snd.snd.fst) h
    · exact congrArg (fun w : SepSpace N L ↦ w.snd.snd.snd.snd.snd) h
  · rintro ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    apply (WithLp.equiv 2 _).injective
    refine Prod.ext (by ext i; rfl) ((WithLp.equiv 2 _).injective (Prod.ext (by ext ℓ; rfl)
      ((WithLp.equiv 2 _).injective (Prod.ext rfl ((WithLp.equiv 2 _).injective (Prod.ext
        (by ext i; rfl) ((WithLp.equiv 2 _).injective (Prod.ext rfl rfl))))))))

lemma sep_multipliers_conic_and_pos {N L k : ℕ} [NeZero L] (hk : 1 ≤ k)
    {μhat : Fin N → ℝ} {sigmaHat : Matrix (Fin N) (Fin N) ℝ}
    {κ₁ κ₂ γ : ℝ} {a b : Fin L → ℝ} {z : Fin N → ℝ} (hz : z ∈ binaryCardSet N k)
    {pStar : ℝ} {α₀ : Fin N → ℝ} {M₀ : Fin L → Matrix.SymmFrobenius (Fin N ⊕ Unit)}
    {MP₀ : Matrix.SymmFrobenius (Fin N ⊕ Unit)} {ρ₀ : Fin N → ℝ} {π₀ γ₀ : ℝ}
    (hne0 : ¬(α₀ = 0 ∧ M₀ = 0 ∧ MP₀ = 0 ∧ ρ₀ = 0 ∧ π₀ = 0 ∧ γ₀ = 0))
    (hsep : ∀ {x p q : Fin N → ℝ} {P Q : Matrix.SymmFrobenius (Fin N)} {r s : ℝ}
      {SQ : Fin L → Matrix.SymmFrobenius (Fin N ⊕ Unit)}
      {SP : Matrix.SymmFrobenius (Fin N ⊕ Unit)} {sx : Fin N → ℝ} {ε : ℝ},
      (∀ ℓ : Fin L, SQ ℓ ∈ ProperCone.psdCone (Fin N ⊕ Unit)) →
      SP ∈ ProperCone.psdCone (Fin N ⊕ Unit) →
      (∀ n : Fin N, z n = 1 → 0 ≤ sx n) →
      0 < ε →
      0 ≤ α₀ ⬝ᵥ (p + ((1 / 2 : ℝ) • q) + Q.toMatrix *ᵥ μhat) +
        (∑ ℓ : Fin L, inner ℝ (M₀ ℓ) (SQ ℓ - blockArrowSymm Q
          ((1 / 2 : ℝ) • q + (1 / 2 : ℝ) • (a ℓ • (diagSupportMatrix z *ᵥ x))) (r + b ℓ))) +
        inner ℝ MP₀ (SP - blockArrowSymm P p s) +
        ρ₀ ⬝ᵥ (sx - diagSupportMatrix z *ᵥ x) +
        π₀ * (1 - ∑ n : Fin N, (diagSupportMatrix z *ᵥ x) n) +
        γ₀ * (lowerPrimalObj μhat sigmaHat κ₁ κ₂ γ x P.toMatrix Q.toMatrix p r s - pStar + ε)) :
    (∀ ℓ : Fin L, M₀ ℓ ∈ ProperCone.psdCone (Fin N ⊕ Unit)) ∧
      MP₀ ∈ ProperCone.psdCone (Fin N ⊕ Unit) ∧
      (∀ n : Fin N, 0 ≤ ρ₀ n) ∧
      0 < γ₀ := by
  let xS : Fin N → ℝ := (k : ℝ)⁻¹ • z
  obtain ⟨PS, QS, pS, qS, rS, sS, hPrimalS, hLMI_LS, hLMI_PS⟩ :=
    exists_lowerPrimal_slater hk μhat a b hz
  let PSymm : Matrix.SymmFrobenius (Fin N) := Matrix.SymmFrobenius.ofIsSymm PS hPrimalS.1.1
  let QSymm : Matrix.SymmFrobenius (Fin N) := Matrix.SymmFrobenius.ofIsSymm QS hPrimalS.1.2.1
  let MLSymm : Fin L → Matrix.SymmFrobenius (Fin N ⊕ Unit) := fun ℓ ↦
    blockArrowSymm QSymm ((1 / 2 : ℝ) • qS + (1 / 2 : ℝ) • (a ℓ • (diagSupportMatrix z *ᵥ xS)))
      (rS + b ℓ)
  let MPSymm : Matrix.SymmFrobenius (Fin N ⊕ Unit) := blockArrowSymm PSymm pS sS
  have hML_mem : ∀ ℓ : Fin L, MLSymm ℓ ∈ ProperCone.psdCone (Fin N ⊕ Unit) := fun ℓ ↦
    ProperCone.mem_psdCone_iff.mpr (by
      rw [toMatrix_blockArrowSymm, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
      exact (hLMI_LS ℓ).posSemidef)
  have hMP_mem : MPSymm ∈ ProperCone.psdCone (Fin N ⊕ Unit) :=
    ProperCone.mem_psdCone_iff.mpr (by
      rw [toMatrix_blockArrowSymm, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
      exact hLMI_PS.posSemidef)
  let sxS : Fin N → ℝ := diagSupportMatrix z *ᵥ xS
  have hsxS : ∀ n : Fin N, z n = 1 → 0 ≤ sxS n :=
    fun n _ ↦ (mem_portfolioSimplex_iff.mp hPrimalS.2).2 n
  have hpS_eq : pS + ((1 / 2 : ℝ) • qS) + QSymm.toMatrix *ᵥ μhat = 0 := by
    rw [Matrix.SymmFrobenius.toMatrix_ofIsSymm]
    ext i
    have hi := congrFun hPrimalS.1.2.2.1 i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢
    linarith
  have hsum_xS : 1 - ∑ n : Fin N, (diagSupportMatrix z *ᵥ xS) n = 0 := by
    rw [(mem_portfolioSimplex_iff.mp hPrimalS.2).1, sub_self]
  let C : ℝ := lowerPrimalObj μhat sigmaHat κ₁ κ₂ γ xS PSymm.toMatrix QSymm.toMatrix pS rS sS -
    pStar
  have hγ₀_nonneg : 0 ≤ γ₀ := by
    by_contra hγ_neg; push Not at hγ_neg
    let ε : ℝ := (|γ₀ * C| + 1) / (-γ₀)
    have hε : 0 < ε := div_pos (by positivity) (neg_pos.mpr hγ_neg)
    have hle := hsep (x := xS) (p := pS) (q := qS) (P := PSymm) (Q := QSymm) (r := rS) (s := sS)
      hML_mem hMP_mem hsxS hε
    have h1 : α₀ ⬝ᵥ (pS + ((1 / 2 : ℝ) • qS) + QSymm.toMatrix *ᵥ μhat) = 0 := by
      rw [hpS_eq, dotProduct_zero]
    have h2 : (∑ ℓ : Fin L, inner ℝ (M₀ ℓ) (MLSymm ℓ - blockArrowSymm QSymm
        ((1 / 2 : ℝ) • qS + (1 / 2 : ℝ) • (a ℓ • (diagSupportMatrix z *ᵥ xS)))
        (rS + b ℓ))) = 0 := Finset.sum_eq_zero fun ℓ _ ↦ by
      change inner ℝ (M₀ ℓ) (MLSymm ℓ - MLSymm ℓ) = 0
      rw [sub_self, inner_zero_right]
    have h3 : inner ℝ MP₀ (MPSymm - blockArrowSymm PSymm pS sS) = 0 := by
      change inner ℝ MP₀ (MPSymm - MPSymm) = 0
      rw [sub_self, inner_zero_right]
    have h4 : ρ₀ ⬝ᵥ (sxS - diagSupportMatrix z *ᵥ xS) = 0 := by
      change ρ₀ ⬝ᵥ (sxS - sxS) = 0
      rw [sub_self, dotProduct_zero]
    have h5 : π₀ * (1 - ∑ n : Fin N, (diagSupportMatrix z *ᵥ xS) n) = 0 := by
      rw [hsum_xS, mul_zero]
    rw [h1, h2, h3, h4, h5] at hle
    have hcancel : γ₀ * ε = -(|γ₀ * C| + 1) := by have := hγ_neg.ne; dsimp [ε]; field_simp
    have hsplit : γ₀ * (lowerPrimalObj μhat sigmaHat κ₁ κ₂ γ xS PSymm.toMatrix QSymm.toMatrix
        pS rS sS - pStar + ε) = γ₀ * C + γ₀ * ε := by dsimp [C]; ring
    rw [hsplit, hcancel] at hle
    linarith [le_abs_self (γ₀ * C)]
  have hM₀_mem : ∀ ℓ : Fin L, M₀ ℓ ∈ ProperCone.psdCone (Fin N ⊕ Unit) := by
    intro ℓ
    rw [← ProperCone.innerDual_psdCone, ProperCone.mem_innerDual]
    intro S hS; rw [real_inner_comm]
    by_contra hneg; push Not at hneg
    let A : ℝ := γ₀ * (C + 1)
    let t : ℝ := (|A| + 1) / (-inner ℝ (M₀ ℓ) S)
    have ht : 0 < t := div_pos (by positivity) (neg_pos.mpr hneg)
    let SQ' : Fin L → Matrix.SymmFrobenius (Fin N ⊕ Unit) :=
      fun ℓ' ↦ if ℓ' = ℓ then MLSymm ℓ' + t • S else MLSymm ℓ'
    have hSQ' : ∀ ℓ' : Fin L, SQ' ℓ' ∈ ProperCone.psdCone (Fin N ⊕ Unit) := by
      intro ℓ'
      dsimp [SQ']
      split_ifs
      · exact (ProperCone.psdCone _).add_mem (hML_mem ℓ')
          ((ProperCone.psdCone _).smul_mem hS ht.le)
      · exact hML_mem ℓ'
    have hle := hsep (x := xS) (p := pS) (q := qS) (P := PSymm) (Q := QSymm) (r := rS) (s := sS)
      hSQ' hMP_mem hsxS zero_lt_one
    have hsum_S : (∑ ℓ' : Fin L, inner ℝ (M₀ ℓ')
        (SQ' ℓ' - blockArrowSymm QSymm
          ((1 / 2 : ℝ) • qS + (1 / 2 : ℝ) • (a ℓ' • (diagSupportMatrix z *ᵥ xS)))
          (rS + b ℓ'))) = t * inner ℝ (M₀ ℓ) S := by
      rw [Finset.sum_eq_single ℓ]
      · change inner ℝ (M₀ ℓ) (SQ' ℓ - MLSymm ℓ) = t * inner ℝ (M₀ ℓ) S
        simp [SQ', add_sub_cancel_left, inner_smul_right]
      · intro ℓ' _ hne'
        change inner ℝ (M₀ ℓ') (SQ' ℓ' - MLSymm ℓ') = 0
        simp [SQ', hne', sub_self]
      · intro habs; exact False.elim (habs (Finset.mem_univ ℓ))
    have h1 : α₀ ⬝ᵥ (pS + ((1 / 2 : ℝ) • qS) + QSymm.toMatrix *ᵥ μhat) = 0 := by
      rw [hpS_eq, dotProduct_zero]
    have h3 : inner ℝ MP₀ (MPSymm - blockArrowSymm PSymm pS sS) = 0 := by
      change inner ℝ MP₀ (MPSymm - MPSymm) = 0
      rw [sub_self, inner_zero_right]
    have h4 : ρ₀ ⬝ᵥ (sxS - diagSupportMatrix z *ᵥ xS) = 0 := by
      change ρ₀ ⬝ᵥ (sxS - sxS) = 0
      rw [sub_self, dotProduct_zero]
    have h5 : π₀ * (1 - ∑ n : Fin N, (diagSupportMatrix z *ᵥ xS) n) = 0 := by
      rw [hsum_xS, mul_zero]
    have h6 : γ₀ * (lowerPrimalObj μhat sigmaHat κ₁ κ₂ γ xS PSymm.toMatrix QSymm.toMatrix
        pS rS sS - pStar + 1) = A := rfl
    rw [h1, hsum_S, h3, h4, h5, h6] at hle
    have hcancel : t * inner ℝ (M₀ ℓ) S = -(|A| + 1) := by
      have := hneg.ne; dsimp [t]; field_simp
    linarith [le_abs_self A]
  have hMP₀_mem : MP₀ ∈ ProperCone.psdCone (Fin N ⊕ Unit) := by
    rw [← ProperCone.innerDual_psdCone, ProperCone.mem_innerDual]
    intro S hS; rw [real_inner_comm]
    by_contra hneg; push Not at hneg
    let A : ℝ := γ₀ * (C + 1)
    let t : ℝ := (|A| + 1) / (-inner ℝ MP₀ S)
    have ht : 0 < t := div_pos (by positivity) (neg_pos.mpr hneg)
    have hSP' : MPSymm + t • S ∈ ProperCone.psdCone (Fin N ⊕ Unit) :=
      (ProperCone.psdCone _).add_mem hMP_mem ((ProperCone.psdCone _).smul_mem hS ht.le)
    have hle := hsep (x := xS) (p := pS) (q := qS) (P := PSymm) (Q := QSymm) (r := rS) (s := sS)
      hML_mem hSP' hsxS zero_lt_one
    have h1 : α₀ ⬝ᵥ (pS + ((1 / 2 : ℝ) • qS) + QSymm.toMatrix *ᵥ μhat) = 0 := by
      rw [hpS_eq, dotProduct_zero]
    have h2 : (∑ ℓ : Fin L, inner ℝ (M₀ ℓ) (MLSymm ℓ - blockArrowSymm QSymm
        ((1 / 2 : ℝ) • qS + (1 / 2 : ℝ) • (a ℓ • (diagSupportMatrix z *ᵥ xS)))
        (rS + b ℓ))) = 0 := Finset.sum_eq_zero fun ℓ _ ↦ by
      change inner ℝ (M₀ ℓ) (MLSymm ℓ - MLSymm ℓ) = 0
      rw [sub_self, inner_zero_right]
    have h3 : inner ℝ MP₀ (MPSymm + t • S - blockArrowSymm PSymm pS sS) = t * inner ℝ MP₀ S := by
      change inner ℝ MP₀ (MPSymm + t • S - MPSymm) = t * inner ℝ MP₀ S
      rw [add_sub_cancel_left, inner_smul_right]
    have h4 : ρ₀ ⬝ᵥ (sxS - diagSupportMatrix z *ᵥ xS) = 0 := by
      change ρ₀ ⬝ᵥ (sxS - sxS) = 0
      rw [sub_self, dotProduct_zero]
    have h5 : π₀ * (1 - ∑ n : Fin N, (diagSupportMatrix z *ᵥ xS) n) = 0 := by
      rw [hsum_xS, mul_zero]
    have h6 : γ₀ * (lowerPrimalObj μhat sigmaHat κ₁ κ₂ γ xS PSymm.toMatrix QSymm.toMatrix
        pS rS sS - pStar + 1) = A := rfl
    rw [h1, h2, h3, h4, h5, h6] at hle
    have hcancel : t * inner ℝ MP₀ S = -(|A| + 1) := by
      have := hneg.ne; dsimp [t]; field_simp
    linarith [le_abs_self A]
  have hρ₀_nonneg : ∀ n : Fin N, 0 ≤ ρ₀ n := by
    intro n
    by_contra hneg; push Not at hneg
    let A : ℝ := γ₀ * (C + 1)
    let t : ℝ := (|A| + 1) / (-ρ₀ n)
    have ht : 0 < t := div_pos (by positivity) (neg_pos.mpr hneg)
    let sx' : Fin N → ℝ := by classical exact sxS + t • Pi.single n 1
    have hsx' : ∀ m : Fin N, z m = 1 → 0 ≤ sx' m := by
      intro m hm1
      classical
      simp only [sx', Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
      have hm := hsxS m hm1
      split_ifs <;> nlinarith
    have hle := hsep (x := xS) (p := pS) (q := qS) (P := PSymm) (Q := QSymm) (r := rS) (s := sS)
      hML_mem hMP_mem hsx' zero_lt_one
    change 0 ≤ α₀ ⬝ᵥ (pS + (1 / 2 : ℝ) • qS + QSymm.toMatrix *ᵥ μhat) +
      (∑ ℓ : Fin L, inner ℝ (M₀ ℓ) (MLSymm ℓ - MLSymm ℓ)) +
      inner ℝ MP₀ (MPSymm - MPSymm) + ρ₀ ⬝ᵥ (sx' - sxS) +
      π₀ * (1 - ∑ n' : Fin N, (diagSupportMatrix z *ᵥ xS) n') + A at hle
    have hzero_sum : (∑ ℓ : Fin L, inner ℝ (M₀ ℓ) (MLSymm ℓ - MLSymm ℓ)) = 0 := by simp [sub_self]
    have hdot_ρ : ρ₀ ⬝ᵥ (sx' - sxS) = t * ρ₀ n := by
      classical
      have hsub : sx' - sxS = t • Pi.single n 1 := add_sub_cancel_left _ _
      rw [hsub]
      simp [dotProduct, Pi.single_apply, mul_comm]
    rw [hpS_eq, dotProduct_zero, hzero_sum, sub_self, inner_zero_right, hdot_ρ, hsum_xS,
      mul_zero] at hle
    have hcancel : t * ρ₀ n = -(|A| + 1) := by have := hneg.ne; dsimp [t]; field_simp
    linarith [le_abs_self A]
  have hρ₀_off : ∀ n : Fin N, z n = 0 → ρ₀ n = 0 := by
    intro n hn0
    refine le_antisymm ?_ (hρ₀_nonneg n)
    by_contra hpos; push Not at hpos
    let A : ℝ := γ₀ * (C + 1)
    let t : ℝ := (|A| + 1) / (ρ₀ n)
    have ht : 0 < t := div_pos (by positivity) hpos
    let sx' : Fin N → ℝ := by classical exact sxS - t • Pi.single n 1
    have hsx' : ∀ m : Fin N, z m = 1 → 0 ≤ sx' m := by
      intro m hm1
      classical
      have hmn : m ≠ n := fun h ↦ by subst h; linarith
      simp only [sx', Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_zero,
        hmn, ↓reduceIte, sub_zero]
      exact hsxS m hm1
    have hle := hsep (x := xS) (p := pS) (q := qS) (P := PSymm) (Q := QSymm) (r := rS) (s := sS)
      hML_mem hMP_mem hsx' zero_lt_one
    change 0 ≤ α₀ ⬝ᵥ (pS + (1 / 2 : ℝ) • qS + QSymm.toMatrix *ᵥ μhat) +
      (∑ ℓ : Fin L, inner ℝ (M₀ ℓ) (MLSymm ℓ - MLSymm ℓ)) +
      inner ℝ MP₀ (MPSymm - MPSymm) + ρ₀ ⬝ᵥ (sx' - sxS) +
      π₀ * (1 - ∑ n' : Fin N, (diagSupportMatrix z *ᵥ xS) n') + A at hle
    have hzero_sum : (∑ ℓ : Fin L, inner ℝ (M₀ ℓ) (MLSymm ℓ - MLSymm ℓ)) = 0 := by simp [sub_self]
    have hdot_ρ : ρ₀ ⬝ᵥ (sx' - sxS) = -(t * ρ₀ n) := by
      classical
      have hsub : sx' - sxS = -(t • Pi.single n 1) := by dsimp [sx']; abel
      rw [hsub]
      simp [dotProduct, Pi.single_apply, mul_comm]
    rw [hpS_eq, dotProduct_zero, hzero_sum, sub_self, inner_zero_right, hdot_ρ, hsum_xS,
      mul_zero] at hle
    have hcancel : t * ρ₀ n = |A| + 1 := by have := hpos.ne'; dsimp [t]; field_simp
    linarith [le_abs_self A]
  refine ⟨hM₀_mem, hMP₀_mem, hρ₀_nonneg, lt_of_le_of_ne hγ₀_nonneg fun h0 ↦ ?_⟩
  have hγ0 : γ₀ = 0 := h0.symm
  -- Evaluate at SQ = 0, SP = 0, sx = 0 to force M₀ = 0, MP₀ = 0, and ρ₀ = 0 simultaneously!
  have hle_zero := hsep (x := xS) (p := pS) (q := qS) (P := PSymm) (Q := QSymm)
    (r := rS) (s := sS) (fun _ ↦ (ProperCone.psdCone _).zero_mem)
    (ProperCone.psdCone _).zero_mem (fun _ _ ↦ le_rfl) zero_lt_one
  change 0 ≤ α₀ ⬝ᵥ (pS + (1 / 2 : ℝ) • qS + QSymm.toMatrix *ᵥ μhat) +
    (∑ ℓ : Fin L, inner ℝ (M₀ ℓ) (0 - MLSymm ℓ)) +
    inner ℝ MP₀ (0 - MPSymm) + ρ₀ ⬝ᵥ (0 - sxS) +
    π₀ * (1 - ∑ n : Fin N, (diagSupportMatrix z *ᵥ xS) n) +
    γ₀ * (C + 1) at hle_zero
  rw [hpS_eq, dotProduct_zero, zero_sub, inner_neg_right, zero_sub, dotProduct_neg, hsum_xS,
    mul_zero, hγ0, zero_mul] at hle_zero
  have hsum_neg : (∑ ℓ : Fin L, inner ℝ (M₀ ℓ) (0 - MLSymm ℓ)) =
      -∑ ℓ : Fin L, inner ℝ (M₀ ℓ) (MLSymm ℓ) := by
    simp [zero_sub, inner_neg_right, Finset.sum_neg_distrib]
  rw [hsum_neg] at hle_zero
  have hM₀_nonneg : ∀ ℓ : Fin L, 0 ≤ inner ℝ (M₀ ℓ) (MLSymm ℓ) := fun ℓ ↦
    ProperCone.inner_nonneg_of_mem_psdCone (hM₀_mem ℓ) (hML_mem ℓ)
  have hMP₀_nonneg : 0 ≤ inner ℝ MP₀ MPSymm :=
    ProperCone.inner_nonneg_of_mem_psdCone hMP₀_mem hMP_mem
  have hρ_sx_nonneg : 0 ≤ ρ₀ ⬝ᵥ sxS :=
    Finset.sum_nonneg fun n _ ↦
      mul_nonneg (hρ₀_nonneg n) ((mem_portfolioSimplex_iff.mp hPrimalS.2).2 n)
  have hM₀_zero : M₀ = 0 := by
    ext ℓ : 1
    by_contra hne
    have hMℓ_ne : M₀ ℓ ≠ 0 := hne
    have hML_int : MLSymm ℓ ∈ interior (ProperCone.psdCone (Fin N ⊕ Unit) : Set _) := by
      rw [ProperCone.mem_interior_psdCone_iff, toMatrix_blockArrowSymm,
        Matrix.SymmFrobenius.toMatrix_ofIsSymm]
      exact hLMI_LS ℓ
    have hMℓ_dual : M₀ ℓ ∈ ProperCone.innerDual (ProperCone.psdCone (Fin N ⊕ Unit) : Set _) := by
      rw [ProperCone.innerDual_psdCone]; exact hM₀_mem ℓ
    have hpos := ProperCone.inner_pos_of_mem_interior_of_mem_innerDual hML_int hMℓ_dual hMℓ_ne
    have hother : 0 ≤ ∑ ℓ' ∈ Finset.univ.erase ℓ, inner ℝ (M₀ ℓ') (MLSymm ℓ') :=
      Finset.sum_nonneg fun ℓ' _ ↦ hM₀_nonneg ℓ'
    have hsum_split := Finset.add_sum_erase Finset.univ
      (fun ℓ' ↦ inner ℝ (M₀ ℓ') (MLSymm ℓ')) (Finset.mem_univ ℓ)
    rw [real_inner_comm] at hpos
    linarith
  have hMP₀_zero : MP₀ = 0 := by
    by_contra hne
    have hMP_int : MPSymm ∈ interior (ProperCone.psdCone (Fin N ⊕ Unit) : Set _) := by
      rw [ProperCone.mem_interior_psdCone_iff, toMatrix_blockArrowSymm,
        Matrix.SymmFrobenius.toMatrix_ofIsSymm]
      exact hLMI_PS
    have hMP_dual : MP₀ ∈ ProperCone.innerDual (ProperCone.psdCone (Fin N ⊕ Unit) : Set _) := by
      rw [ProperCone.innerDual_psdCone]; exact hMP₀_mem
    have hpos := ProperCone.inner_pos_of_mem_interior_of_mem_innerDual hMP_int hMP_dual hne
    have hsum_nonneg : 0 ≤ ∑ ℓ : Fin L, inner ℝ (M₀ ℓ) (MLSymm ℓ) :=
      Finset.sum_nonneg fun ℓ _ ↦ hM₀_nonneg ℓ
    rw [real_inner_comm] at hpos
    linarith
  have hρ₀_zero : ρ₀ = 0 := by
    have hdot_zero : ρ₀ ⬝ᵥ sxS = 0 := by
      have hsum_nonneg : 0 ≤ ∑ ℓ : Fin L, inner ℝ (M₀ ℓ) (MLSymm ℓ) :=
        Finset.sum_nonneg fun ℓ _ ↦ hM₀_nonneg ℓ
      linarith
    ext n
    change ρ₀ n = 0
    rcases hz.1 n with hn0 | hn1
    · exact hρ₀_off n hn0
    · have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsx_pos : 0 < sxS n := by
        dsimp [sxS, xS]
        rw [diagSupportMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, hn1]
        simpa using inv_pos.mpr hk_pos
      have hterm_zero : ρ₀ n * sxS n = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
          mul_nonneg (hρ₀_nonneg m) ((mem_portfolioSimplex_iff.mp hPrimalS.2).2 m)).mp hdot_zero n
          (Finset.mem_univ n)
      exact (mul_eq_zero.mp hterm_zero).resolve_right hsx_pos.ne'
  have hα₀_zero : α₀ = 0 := by
    ext i
    change α₀ i = 0
    classical
    have h1 := hsep (x := xS) (p := pS + Pi.single i 1) (q := qS) (P := PSymm) (Q := QSymm)
      (r := rS) (s := sS) (fun _ ↦ (ProperCone.psdCone _).zero_mem)
      (ProperCone.psdCone _).zero_mem hsxS zero_lt_one
    have h2 := hsep (x := xS) (p := pS - Pi.single i 1) (q := qS) (P := PSymm) (Q := QSymm)
      (r := rS) (s := sS) (fun _ ↦ (ProperCone.psdCone _).zero_mem)
      (ProperCone.psdCone _).zero_mem hsxS zero_lt_one
    have hp1 : (pS + Pi.single i 1) + ((1 / 2 : ℝ) • qS) + QSymm.toMatrix *ᵥ μhat =
        Pi.single i 1 := by
      ext j; have hj := congrFun hpS_eq j
      simp only [Pi.add_apply, Pi.zero_apply] at hj ⊢; linarith
    have hp2 : (pS - Pi.single i 1) + ((1 / 2 : ℝ) • qS) + QSymm.toMatrix *ᵥ μhat =
        -Pi.single i 1 := by
      ext j; have hj := congrFun hpS_eq j
      simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hj ⊢; linarith
    simp only [hM₀_zero, Pi.zero_apply, inner_zero_left, Finset.sum_const_zero, hMP₀_zero,
      hρ₀_zero, zero_dotProduct, hsum_xS, hγ0, mul_zero, zero_mul, add_zero, hp1, hp2] at h1 h2
    simp only [dotProduct, Pi.single_apply, Pi.neg_apply, mul_ite, mul_one, mul_zero,
      neg_ite, neg_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h1 h2
    linarith
  have hπ₀_zero : π₀ = 0 := by
    have h1 := hsep (x := 0) (p := pS) (q := qS) (P := PSymm) (Q := QSymm)
      (r := rS) (s := sS) (fun _ ↦ (ProperCone.psdCone _).zero_mem)
      (ProperCone.psdCone _).zero_mem (fun _ _ ↦ le_rfl) zero_lt_one
    have h2 := hsep (x := (2 : ℝ) • xS) (p := pS) (q := qS) (P := PSymm) (Q := QSymm)
      (r := rS) (s := sS) (fun _ ↦ (ProperCone.psdCone _).zero_mem)
      (ProperCone.psdCone _).zero_mem (fun n hn ↦ mul_nonneg zero_le_two (hsxS n hn)) zero_lt_one
    have hsum2 : 1 - ∑ n : Fin N, (diagSupportMatrix z *ᵥ ((2 : ℝ) • xS)) n = -1 := by
      have hzx2 : ∑ n : Fin N, (diagSupportMatrix z *ᵥ ((2 : ℝ) • xS)) n =
          2 * ∑ n : Fin N, (diagSupportMatrix z *ᵥ xS) n := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ ↦ by
          simp only [diagSupportMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]; ring
      rw [hzx2, (mem_portfolioSimplex_iff.mp hPrimalS.2).1]
      ring
    simp only [hα₀_zero, hM₀_zero, Pi.zero_apply, inner_zero_left, Finset.sum_const_zero,
      hMP₀_zero, hρ₀_zero, zero_dotProduct, hγ0, zero_mul, add_zero, zero_add] at h1 h2
    simp only [Matrix.mulVec_zero, Pi.zero_apply, Finset.sum_const_zero, sub_zero, mul_one] at h1
    rw [hsum2] at h2
    linarith
  exact hne0 ⟨hα₀_zero, hM₀_zero, hMP₀_zero, hρ₀_zero, hπ₀_zero, hγ0⟩

/-- Optimal-value equivalence between the MISDO problem `\eqref{prob:reg_dist_robust_primal}` and
the bilevel problem `\eqref{prob:master}`–`\eqref{prob:lower_primal}` for `1 ≤ k ≤ N` and
`0 < γ`. -/
theorem sInf_misdoObj_eq_sInf_lowerPrimalVal {N L k : ℕ} [NeZero L] (hk : 1 ≤ k) (hkN : k ≤ N)
    (μhat : Fin N → ℝ) {sigmaHat : Matrix (Fin N) (Fin N) ℝ} (hSigma : sigmaHat.PosDef)
    {κ₁ κ₂ γ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hγ : 0 < γ) (a b : Fin L → ℝ) :
    sInf {v : ℝ | ∃ (x : Fin N → ℝ) (P Q : Matrix (Fin N) (Fin N) ℝ) (p q : Fin N → ℝ)
        (r s : ℝ) (z : Fin N → ℝ), IsMISDOFeasible k μhat a b x P Q p q r s z ∧
          v = misdoObj μhat sigmaHat κ₁ κ₂ γ x P Q p r s} =
      sInf ((lowerPrimalVal μhat sigmaHat κ₁ κ₂ γ a b) '' binaryCardSet N k) := by
  obtain ⟨z₀, hz₀⟩ := (binaryCardSet_nonempty_iff N k).mpr hkN
  let x₀ : Fin N → ℝ := (k : ℝ)⁻¹ • z₀
  obtain ⟨P₀, Q₀, p₀, q₀, r₀, s₀, hPrimal₀, -, -⟩ := exists_lowerPrimal_slater hk μhat a b hz₀
  have hPrimal₀' : IsLowerPrimalFeasible μhat a b z₀ x₀ P₀ Q₀ p₀ q₀ r₀ s₀ := hPrimal₀
  have hZx₀ : diagSupportMatrix z₀ *ᵥ x₀ = x₀ := by
    ext n; simp only [diagSupportMatrix_mulVec_apply, x₀, Pi.smul_apply, smul_eq_mul]
    rcases hz₀.1 n with h0 | h1
    · simp [h0]
    · simp [h1]
  have hx₀_misdo : IsMISDOFeasible k μhat a b x₀ P₀ Q₀ p₀ q₀ r₀ s₀ z₀ := by
    rw [isMISDOFeasible_iff, isDROFeasible_iff]
    have hP₀1 := hPrimal₀'.1
    have hP₀2 := hPrimal₀'.2
    rw [hZx₀] at hP₀1 hP₀2
    refine ⟨hP₀1, hP₀2, hz₀, fun n hn ↦ ?_⟩
    simp [x₀, hn]
  let S_M : Set ℝ := {v : ℝ | ∃ (x : Fin N → ℝ) (P Q : Matrix (Fin N) (Fin N) ℝ) (p q : Fin N → ℝ)
    (r s : ℝ) (z : Fin N → ℝ), IsMISDOFeasible k μhat a b x P Q p q r s z ∧
      v = misdoObj μhat sigmaHat κ₁ κ₂ γ x P Q p r s}
  have hne_M : S_M.Nonempty := ⟨_, x₀, P₀, Q₀, p₀, q₀, r₀, s₀, z₀, hx₀_misdo, rfl⟩
  have hne_B : ((lowerPrimalVal μhat sigmaHat κ₁ κ₂ γ a b) '' binaryCardSet N k).Nonempty :=
    ⟨_, z₀, hz₀, rfl⟩
  obtain ⟨ωL, BL, βL, ηL, lamL, πL, hDualL, -, -, -⟩ :=
    exists_lowerDual_slater μhat hSigma hκ₁ hκ₂ a
  have hbdd_M : BddBelow S_M := by
    refine ⟨-((γ / 2) * (∑ n : Fin N, ωL n * ωL n)) - (∑ ℓ : Fin L, ηL ℓ * b ℓ) + πL, ?_⟩
    rintro _ ⟨x, P, Q, p, q, r, s, z, ⟨hInner, hxSimp, hzCard, himp⟩, rfl⟩
    have hZx : x = diagSupportMatrix z *ᵥ x :=
      (eq_diagSupportMatrix_mulVec_iff_zero_imp hzCard.1 x).mp himp
    have hPrimal : IsLowerPrimalFeasible μhat a b z x P Q p q r s := by
      rw [isLowerPrimalFeasible_iff, ← hZx]; exact ⟨hInner, hxSimp⟩
    have hweak := lowerDualObj_le_lowerPrimalObj hγ hzCard.1 hPrimal hDualL
    have hz_sum : z ⬝ᵥ (ωL * ωL) ≤ ∑ n : Fin N, ωL n * ωL n := by
      refine Finset.sum_le_sum fun n _ ↦ ?_
      simp only [Pi.mul_apply]
      rcases hzCard.1 n with h0 | h1
      · rw [h0, zero_mul]; exact mul_self_nonneg _
      · rw [h1, one_mul]
    rw [lowerDualObj_def, lowerPrimalObj_def] at hweak
    rw [misdoObj_def]
    nlinarith
  have hbdd_z : ∀ z ∈ binaryCardSet N k,
      BddBelow {v : ℝ | ∃ (x : Fin N → ℝ) (P Q : Matrix (Fin N) (Fin N) ℝ) (p q : Fin N → ℝ)
        (r s : ℝ), IsLowerPrimalFeasible μhat a b z x P Q p q r s ∧
          v = lowerPrimalObj μhat sigmaHat κ₁ κ₂ γ x P Q p r s} := by
    intro z hz
    refine ⟨lowerDualObj γ b z ωL ηL πL, ?_⟩
    rintro _ ⟨x, P, Q, p, q, r, s, hPrimal, rfl⟩
    exact lowerDualObj_le_lowerPrimalObj hγ hz.1 hPrimal hDualL
  change sInf S_M = sInf ((lowerPrimalVal μhat sigmaHat κ₁ κ₂ γ a b) '' binaryCardSet N k)
  refine le_antisymm ?_ ?_
  · refine le_csInf hne_B ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [lowerPrimalVal_def]
    refine le_csInf ?_ ?_
    · obtain ⟨P, Q, p, q, r, s, hPrimal, -, -⟩ := exists_lowerPrimal_slater hk μhat a b hz
      exact ⟨_, (k : ℝ)⁻¹ • z, P, Q, p, q, r, s, hPrimal, rfl⟩
    · rintro _ ⟨x, P, Q, p, q, r, s, hPrimal, rfl⟩
      obtain ⟨hPrimal', hle'⟩ := diagSupportMatrix_mulVec_lowerPrimal_le hγ hz.1 hPrimal
      have hZx : diagSupportMatrix z *ᵥ (diagSupportMatrix z *ᵥ x) = diagSupportMatrix z *ᵥ x := by
        ext n; simp only [diagSupportMatrix_mulVec_apply]
        rcases hz.1 n with h0 | h1
        · simp [h0]
        · simp [h1]
      have hmisdo : IsMISDOFeasible k μhat a b (diagSupportMatrix z *ᵥ x) P Q p q r s z := by
        rw [isMISDOFeasible_iff, isDROFeasible_iff]
        have hP'1 := hPrimal'.1
        have hP'2 := hPrimal'.2
        rw [hZx] at hP'1 hP'2
        refine ⟨hP'1, hP'2, hz, fun n hn ↦ ?_⟩
        simp [hn]
      exact (csInf_le hbdd_M
        ⟨diagSupportMatrix z *ᵥ x, P, Q, p, q, r, s, z, hmisdo, rfl⟩).trans hle'
  · refine le_csInf hne_M ?_
    rintro _ ⟨x, P, Q, p, q, r, s, z, ⟨hInner, hxSimp, hzCard, himp⟩, rfl⟩
    have hZx : x = diagSupportMatrix z *ᵥ x :=
      (eq_diagSupportMatrix_mulVec_iff_zero_imp hzCard.1 x).mp himp
    have hPrimal : IsLowerPrimalFeasible μhat a b z x P Q p q r s := by
      rw [isLowerPrimalFeasible_iff, ← hZx]; exact ⟨hInner, hxSimp⟩
    have hbdd_B : BddBelow ((lowerPrimalVal μhat sigmaHat κ₁ κ₂ γ a b) '' binaryCardSet N k) := by
      refine ⟨sInf S_M, ?_⟩
      rintro _ ⟨z', hz', rfl⟩
      rw [lowerPrimalVal_def]
      refine le_csInf ?_ ?_
      · obtain ⟨P', Q', p', q', r', s', hPrimal', -, -⟩ :=
          exists_lowerPrimal_slater hk μhat a b hz'
        exact ⟨_, (k : ℝ)⁻¹ • z', P', Q', p', q', r', s', hPrimal', rfl⟩
      · rintro _ ⟨x', P', Q', p', q', r', s', hPrimal', rfl⟩
        obtain ⟨hPrimal'', hle''⟩ := diagSupportMatrix_mulVec_lowerPrimal_le hγ hz'.1 hPrimal'
        have hZx' : diagSupportMatrix z' *ᵥ (diagSupportMatrix z' *ᵥ x') =
            diagSupportMatrix z' *ᵥ x' := by
          ext n; simp only [diagSupportMatrix_mulVec_apply]
          rcases hz'.1 n with h0 | h1
          · simp [h0]
          · simp [h1]
        have hmisdo' :
            IsMISDOFeasible k μhat a b (diagSupportMatrix z' *ᵥ x') P' Q' p' q' r' s' z' := by
          rw [isMISDOFeasible_iff, isDROFeasible_iff]
          have hP''1 := hPrimal''.1
          have hP''2 := hPrimal''.2
          rw [hZx'] at hP''1 hP''2
          refine ⟨hP''1, hP''2, hz', fun n hn ↦ ?_⟩
          simp [hn]
        exact (csInf_le hbdd_M ⟨diagSupportMatrix z' *ᵥ x', P', Q', p', q', r', s', z',
          hmisdo', rfl⟩).trans hle''
    exact (csInf_le hbdd_B ⟨z, hzCard, rfl⟩).trans
      (csInf_le (hbdd_z z hzCard) ⟨x, P, Q, p, q, r, s, hPrimal, rfl⟩)

/-- Global minimizer equivalence between `\eqref{prob:reg_dist_robust_primal}` and the bilevel
problem `\eqref{prob:master}`–`\eqref{prob:lower_primal}` when `1 ≤ k`, `0 < κ₁`, `0 < κ₂`,
`0 < γ`, and `sigmaHat.PosDef`. -/
theorem isMinOn_misdo_iff_bilevel {N L k : ℕ} [NeZero L] (hk : 1 ≤ k) (μhat : Fin N → ℝ)
    {sigmaHat : Matrix (Fin N) (Fin N) ℝ} (hSigma : sigmaHat.PosDef)
    {κ₁ κ₂ γ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hγ : 0 < γ) (a b : Fin L → ℝ)
    {xStar : Fin N → ℝ} {PStar QStar : Matrix (Fin N) (Fin N) ℝ} {pStar qStar : Fin N → ℝ}
    {rStar sStar : ℝ} {zStar : Fin N → ℝ} :
    (IsMISDOFeasible k μhat a b xStar PStar QStar pStar qStar rStar sStar zStar ∧
      ∀ x P Q p q r s z, IsMISDOFeasible k μhat a b x P Q p q r s z →
        misdoObj μhat sigmaHat κ₁ κ₂ γ xStar PStar QStar pStar rStar sStar ≤
          misdoObj μhat sigmaHat κ₁ κ₂ γ x P Q p r s) ↔
      (zStar ∈ binaryCardSet N k ∧
        IsMinOn (lowerPrimalVal μhat sigmaHat κ₁ κ₂ γ a b) (binaryCardSet N k) zStar ∧
        IsLowerPrimalFeasible μhat a b zStar xStar PStar QStar pStar qStar rStar sStar ∧
        xStar = diagSupportMatrix zStar *ᵥ xStar ∧
        lowerPrimalObj μhat sigmaHat κ₁ κ₂ γ xStar PStar QStar pStar rStar sStar =
          lowerPrimalVal μhat sigmaHat κ₁ κ₂ γ a b zStar) := by
  obtain ⟨ωL, BL, βL, ηL, lamL, πL, hDualL, -, -, -⟩ :=
    exists_lowerDual_slater μhat hSigma hκ₁ hκ₂ a
  have hbdd_z : ∀ z ∈ binaryCardSet N k,
      BddBelow {v : ℝ | ∃ (x : Fin N → ℝ) (P Q : Matrix (Fin N) (Fin N) ℝ) (p q : Fin N → ℝ)
        (r s : ℝ), IsLowerPrimalFeasible μhat a b z x P Q p q r s ∧
          v = lowerPrimalObj μhat sigmaHat κ₁ κ₂ γ x P Q p r s} := by
    intro z hz
    refine ⟨lowerDualObj γ b z ωL ηL πL, ?_⟩
    rintro _ ⟨x, P, Q, p, q, r, s, hPrimal, rfl⟩
    exact lowerDualObj_le_lowerPrimalObj hγ hz.1 hPrimal hDualL
  constructor
  · rintro ⟨⟨hInner, hxSimp, hzStar, himpStar⟩, hmin⟩
    have hZxStar : xStar = diagSupportMatrix zStar *ᵥ xStar :=
      (eq_diagSupportMatrix_mulVec_iff_zero_imp hzStar.1 xStar).mp himpStar
    have hPrimalStar :
        IsLowerPrimalFeasible μhat a b zStar xStar PStar QStar pStar qStar rStar sStar := by
      rw [isLowerPrimalFeasible_iff, ← hZxStar]; exact ⟨hInner, hxSimp⟩
    have hvalStar : lowerPrimalObj μhat sigmaHat κ₁ κ₂ γ xStar PStar QStar pStar rStar sStar =
        lowerPrimalVal μhat sigmaHat κ₁ κ₂ γ a b zStar := by
      refine le_antisymm ?_ (csInf_le (hbdd_z zStar hzStar)
        ⟨xStar, PStar, QStar, pStar, qStar, rStar, sStar, hPrimalStar, rfl⟩)
      rw [lowerPrimalVal_def]
      refine le_csInf ?_ ?_
      · obtain ⟨P, Q, p, q, r, s, hPrimal, -, -⟩ := exists_lowerPrimal_slater hk μhat a b hzStar
        exact ⟨_, (k : ℝ)⁻¹ • zStar, P, Q, p, q, r, s, hPrimal, rfl⟩
      · rintro _ ⟨x, P, Q, p, q, r, s, hPrimal, rfl⟩
        obtain ⟨hPrimal', hle'⟩ := diagSupportMatrix_mulVec_lowerPrimal_le hγ hzStar.1 hPrimal
        have hZx : diagSupportMatrix zStar *ᵥ (diagSupportMatrix zStar *ᵥ x) =
            diagSupportMatrix zStar *ᵥ x := by
          ext n; simp only [diagSupportMatrix_mulVec_apply]
          rcases hzStar.1 n with h0 | h1
          · simp [h0]
          · simp [h1]
        have hmisdo :
            IsMISDOFeasible k μhat a b (diagSupportMatrix zStar *ᵥ x) P Q p q r s zStar := by
          rw [isMISDOFeasible_iff, isDROFeasible_iff]
          have hP'1 := hPrimal'.1
          have hP'2 := hPrimal'.2
          rw [hZx] at hP'1 hP'2
          refine ⟨hP'1, hP'2, hzStar, fun n hn ↦ ?_⟩
          simp [hn]
        exact (hmin _ _ _ _ _ _ _ _ hmisdo).trans hle'
    refine ⟨hzStar, ?_, hPrimalStar, hZxStar, hvalStar⟩
    intro z hz
    rw [Set.mem_ofPred_eq, ← hvalStar, lowerPrimalVal_def]
    refine le_csInf ?_ ?_
    · obtain ⟨P, Q, p, q, r, s, hPrimal, -, -⟩ := exists_lowerPrimal_slater hk μhat a b hz
      exact ⟨_, (k : ℝ)⁻¹ • z, P, Q, p, q, r, s, hPrimal, rfl⟩
    · rintro _ ⟨x, P, Q, p, q, r, s, hPrimal, rfl⟩
      obtain ⟨hPrimal', hle'⟩ := diagSupportMatrix_mulVec_lowerPrimal_le hγ hz.1 hPrimal
      have hZx : diagSupportMatrix z *ᵥ (diagSupportMatrix z *ᵥ x) =
          diagSupportMatrix z *ᵥ x := by
        ext n; simp only [diagSupportMatrix_mulVec_apply]
        rcases hz.1 n with h0 | h1
        · simp [h0]
        · simp [h1]
      have hmisdo : IsMISDOFeasible k μhat a b (diagSupportMatrix z *ᵥ x) P Q p q r s z := by
        rw [isMISDOFeasible_iff, isDROFeasible_iff]
        have hP'1 := hPrimal'.1
        have hP'2 := hPrimal'.2
        rw [hZx] at hP'1 hP'2
        refine ⟨hP'1, hP'2, hz, fun n hn ↦ ?_⟩
        simp [hn]
      exact (hmin _ _ _ _ _ _ _ _ hmisdo).trans hle'
  · rintro ⟨hzStar, hminZ, hPrimalStar, hZxStar, hvalStar⟩
    have hmisdoStar :
        IsMISDOFeasible k μhat a b xStar PStar QStar pStar qStar rStar sStar zStar := by
      rw [isMISDOFeasible_iff, isDROFeasible_iff]
      refine ⟨by simpa [← hZxStar] using hPrimalStar.1, by simpa [← hZxStar] using hPrimalStar.2,
        hzStar, (eq_diagSupportMatrix_mulVec_iff_zero_imp hzStar.1 xStar).mpr hZxStar⟩
    refine ⟨hmisdoStar, fun x P Q p q r s z ⟨hInner, hxSimp, hzCard, himp⟩ ↦ ?_⟩
    have hZx : x = diagSupportMatrix z *ᵥ x :=
      (eq_diagSupportMatrix_mulVec_iff_zero_imp hzCard.1 x).mp himp
    have hPrimal : IsLowerPrimalFeasible μhat a b z x P Q p q r s := by
      rw [isLowerPrimalFeasible_iff, ← hZx]; exact ⟨hInner, hxSimp⟩
    have h1 := hminZ hzCard
    have h2 := csInf_le (hbdd_z z hzCard) ⟨x, P, Q, p, q, r, s, hPrimal, rfl⟩
    change lowerPrimalVal μhat sigmaHat κ₁ κ₂ γ a b zStar ≤
      lowerPrimalVal μhat sigmaHat κ₁ κ₂ γ a b z at h1
    change lowerPrimalVal μhat sigmaHat κ₁ κ₂ γ a b z ≤
      lowerPrimalObj μhat sigmaHat κ₁ κ₂ γ x P Q p r s at h2
    rw [lowerPrimalObj_def] at hvalStar h2
    rw [misdoObj_def, misdoObj_def]
    linarith

end LowerLevelDuality

end Papers.arxiv_2112_12454
