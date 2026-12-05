module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianping Ye, Caleb Wan, Samy Wu Fung,
   "Adaptive Uncertainty-Weighted ADMM for Distributed Optimization", arXiv:2109.01089,
   https://arxiv.org/abs/2109.01089. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.GibbsMeasuresAs.LogSumExp
public import Papers.arxiv_2109_01089.Convergence

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Machine Learning Consensus Models and Intended-Domain Instantiation

Formalization of the distributed machine learning objective models in Section 5 and the 2D denoising
weighted-averaging model in Section 3.3 of Jianping Ye,
Caleb Wan, and Samy Wu Fung, *Adaptive Uncertainty-Weighted ADMM for Distributed Optimization*
(`arXiv:2109.01089`, `mainJANO_revised.tex`), formalized under standard Lean axioms. Every local
loss and global regularizer is proved convex on canonical `Mathlib` and `PaperLib` carriers
(reusing `Finset.logSumExp` and `Finset.softmax` from
`PaperLib.Analysis.GibbsMeasuresAs.LogSumExp`), and the AUQ-ADMM convergence theorems are
jointly instantiated on a non-degenerate distributed least-squares / Tikhonov consensus problem.

## Main declarations

- **Quadrant denoising weighted averaging (`§3.3`)**:
  `Papers.arxiv_2109_01089.denoisingLocalLoss`,
  `Papers.arxiv_2109_01089.denoisingGlobalReg`,
  `Papers.arxiv_2109_01089.convexOn_denoisingLocalLoss`,
  `Papers.arxiv_2109_01089.convexOn_denoisingGlobalReg`,
  `Papers.arxiv_2109_01089.denoisingWeightedVUpdate`,
  `Papers.arxiv_2109_01089.isMinOn_denoisingWeightedVUpdate`.
- **Elastic Net regression (`§5.4`)**:
  `Papers.arxiv_2109_01089.leastSquaresLoss`,
  `Papers.arxiv_2109_01089.elasticNetReg`,
  `Papers.arxiv_2109_01089.convexOn_leastSquaresLoss`,
  `Papers.arxiv_2109_01089.convexOn_elasticNetReg`.
- **Multinomial logistic regression with Tikhonov regularization (`§5.5`)**:
  `Papers.arxiv_2109_01089.multinomialLogisticLoss`,
  `Papers.arxiv_2109_01089.multinomialLogisticLoss_eq_neg_sum_log_softmax`,
  `Papers.arxiv_2109_01089.multinomialLogisticLoss_eq_sum_logSumExp_sub`,
  `Papers.arxiv_2109_01089.convexOn_multinomialLogisticLoss`,
  `Papers.arxiv_2109_01089.tikhonovReg`,
  `Papers.arxiv_2109_01089.convexOn_tikhonovReg`.
- **Smoothed soft-margin Support Vector Machine (`§5.6`)**:
  `Papers.arxiv_2109_01089.smoothedHinge`,
  `Papers.arxiv_2109_01089.convexOn_smoothedHinge`,
  `Papers.arxiv_2109_01089.smoothedSVMLoss`,
  `Papers.arxiv_2109_01089.convexOn_smoothedSVMLoss`.
- **Intended-domain AUQ-ADMM convergence instantiation**:
  `Papers.arxiv_2109_01089.exists_nontrivial_auqADMM_witness`.

## Source correspondence

Anchored to `mainJANO_revised.tex` (`arXiv:2109.01089`):

- `\label{subsec: weightIllustration}` (Section 3.3, Eqs. (3.4)–(3.5)): `denoisingLocalLoss`,
  `denoisingGlobalReg`, `convexOn_denoisingLocalLoss`, `convexOn_denoisingGlobalReg`,
  `denoisingWeightedVUpdate`, `isMinOn_denoisingWeightedVUpdate`.
- `\label{eq: ElasticNet}` (Section 5.4, Eq. (5.1)): `leastSquaresLoss`, `elasticNetReg`,
  `convexOn_leastSquaresLoss`, `convexOn_elasticNetReg`.
- `\label{eq: MultiReg}` (Section 5.5, Eq. (5.2)): `multinomialLogisticLoss`,
  `multinomialLogisticLoss_eq_neg_sum_log_softmax`,
  `multinomialLogisticLoss_eq_sum_logSumExp_sub`, `convexOn_multinomialLogisticLoss`,
  `tikhonovReg`, `convexOn_tikhonovReg`.
- `\label{eqn: SVM}` (Section 5.6, Eq. (5.3)): `smoothedHinge`, `convexOn_smoothedHinge`,
  `smoothedSVMLoss`, `convexOn_smoothedSVMLoss`.
- Joint intended-domain instantiation of `\label{lemma: WeightConvg}`,
  and `\label{Thm1}`: `exists_nontrivial_auqADMM_witness`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2109_01089

open Finset Filter Topology Optimization.ConsensusADMM

/-! ### Convexity Helpers -/

section Helpers

/-- Jensen inequality `(a * r₁ + b * r₂)² ≤ a * r₁² + b * r₂²` for convex weights `a, b ≥ 0`,
`a + b = 1`. -/
private lemma sq_convex_comb_le {r₁ r₂ a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * r₁ + b * r₂) ^ 2 ≤ a * r₁ ^ 2 + b * r₂ ^ 2 := by
  have hdiff : a * r₁ ^ 2 + b * r₂ ^ 2 - (a * r₁ + b * r₂) ^ 2 = a * b * (r₁ - r₂) ^ 2 := by
    have h1 : 1 - a = b := by linarith
    have h2 : 1 - b = a := by linarith
    calc a * r₁ ^ 2 + b * r₂ ^ 2 - (a * r₁ + b * r₂) ^ 2
        = a * (1 - a) * r₁ ^ 2 + b * (1 - b) * r₂ ^ 2 - 2 * a * b * r₁ * r₂ := by ring
      _ = a * b * (r₁ - r₂) ^ 2 := by rw [h1, h2]; ring
  have hnn : 0 ≤ a * b * (r₁ - r₂) ^ 2 := mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
  linarith

end Helpers

/-! ### Section 3.3: Denoising Weighted Averaging -/

section Denoising

variable {N n : ℕ}

/-- Local quadratic data-fidelity objective `(1 / 2) ‖u - b_j‖₂²` for a distributed denoising
worker with observation vector `b_j`. -/
def denoisingLocalLoss (b_j : Fin n → ℝ) (u : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ d : Fin n, (u d - b_j d) ^ 2

theorem denoisingLocalLoss_def (b_j u : Fin n → ℝ) :
    denoisingLocalLoss b_j u = (1 / 2 : ℝ) * ∑ d : Fin n, (u d - b_j d) ^ 2 := by rfl

/-- Global Tikhonov regularization `(α / 2) ‖v‖₂²` for a distributed denoising consensus problem. -/
def denoisingGlobalReg (alpha : ℝ) (v : Fin n → ℝ) : ℝ :=
  (alpha / 2) * ∑ d : Fin n, (v d) ^ 2

theorem denoisingGlobalReg_def (alpha : ℝ) (v : Fin n → ℝ) :
    denoisingGlobalReg alpha v = (alpha / 2) * ∑ d : Fin n, (v d) ^ 2 := by rfl

/-- Convexity of `denoisingLocalLoss b_j` on `ℝⁿ`. -/
theorem convexOn_denoisingLocalLoss (b_j : Fin n → ℝ) :
    ConvexOn ℝ Set.univ (denoisingLocalLoss b_j) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [denoisingLocalLoss, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hcoord : ∀ d : Fin n,
      (a * x d + b * y d - b_j d) ^ 2 ≤ a * (x d - b_j d) ^ 2 + b * (y d - b_j d) ^ 2 := by
    intro d
    have hlin : a * x d + b * y d - b_j d = a * (x d - b_j d) + b * (y d - b_j d) := by
      calc a * x d + b * y d - b_j d = a * x d + b * y d - (a + b) * b_j d := by
            rw [hab, one_mul]
        _ = a * (x d - b_j d) + b * (y d - b_j d) := by ring
    rw [hlin]
    exact sq_convex_comb_le ha hb hab
  calc (1 / 2 : ℝ) * ∑ d : Fin n, (a * x d + b * y d - b_j d) ^ 2
      ≤ (1 / 2 : ℝ) * ∑ d : Fin n, (a * (x d - b_j d) ^ 2 + b * (y d - b_j d) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun d _ ↦ hcoord d) (by norm_num)
    _ = a * ((1 / 2 : ℝ) * ∑ d : Fin n, (x d - b_j d) ^ 2) +
        b * ((1 / 2 : ℝ) * ∑ d : Fin n, (y d - b_j d) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

/-- Convexity of `denoisingGlobalReg alpha` on `ℝⁿ` for `α ≥ 0`. -/
theorem convexOn_denoisingGlobalReg {alpha : ℝ} (halpha : 0 ≤ alpha) :
    ConvexOn ℝ Set.univ (denoisingGlobalReg (n := n) alpha) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [denoisingGlobalReg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc (alpha / 2) * ∑ d : Fin n, (a * x d + b * y d) ^ 2
      ≤ (alpha / 2) * ∑ d : Fin n, (a * (x d) ^ 2 + b * (y d) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun d _ ↦ sq_convex_comb_le ha hb hab) (by linarith)
    _ = a * ((alpha / 2) * ∑ d : Fin n, (x d) ^ 2) +
        b * ((alpha / 2) * ∑ d : Fin n, (y d) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

/-- Closed-form weighted-averaging `v`-update
`v⁺_d = (∑_j (w_{j,d} u_{j,d} - λ_{j,d})) / (α + ∑_j w_{j,d})` for the quadratic Tikhonov
regularizer `(α / 2) ‖v‖₂²`. -/
def denoisingWeightedVUpdate (alpha : ℝ) (w u lam : Fin N → Fin n → ℝ) : Fin n → ℝ :=
  fun d ↦ (∑ j : Fin N, (w j d * u j d - lam j d)) / (alpha + ∑ j : Fin N, w j d)

theorem denoisingWeightedVUpdate_def (alpha : ℝ) (w u lam : Fin N → Fin n → ℝ) :
    denoisingWeightedVUpdate alpha w u lam =
      fun d ↦ (∑ j : Fin N, (w j d * u j d - lam j d)) / (alpha + ∑ j : Fin N, w j d) := by rfl

/-- Exact global optimality of `denoisingWeightedVUpdate` for `vSubproblemObj` when `w > 0` and
`α + ∑_j w_{j,d} > 0`. -/
theorem isMinOn_denoisingWeightedVUpdate {alpha : ℝ} {w : Fin N → Fin n → ℝ}
    (hw : ∀ j d, 0 < w j d) (hdenom : ∀ d, 0 < alpha + ∑ j : Fin N, w j d)
    (u lam : Fin N → Fin n → ℝ) :
    IsMinOn (vSubproblemObj (denoisingGlobalReg alpha) w u lam) Set.univ
      (denoisingWeightedVUpdate alpha w u lam) := by
  intro v _
  set vStar := denoisingWeightedVUpdate alpha w u lam
  change vSubproblemObj (denoisingGlobalReg alpha) w u lam vStar ≤
    vSubproblemObj (denoisingGlobalReg alpha) w u lam v
  simp only [vSubproblemObj_def, denoisingGlobalReg]
  have hswap : ∀ z : Fin n → ℝ,
      ∑ j : Fin N, ∑ d : Fin n, w j d * (z d - u j d + lam j d / w j d) ^ 2 =
      ∑ d : Fin n, ∑ j : Fin N, w j d * (z d - u j d + lam j d / w j d) ^ 2 := fun _ ↦
    Finset.sum_comm
  rw [hswap vStar, hswap v]
  have hcoord : ∀ d : Fin n,
      (alpha / 2) * (v d) ^ 2 +
        (1 / 2 : ℝ) * ∑ j : Fin N, w j d * (v d - u j d + lam j d / w j d) ^ 2 -
      ((alpha / 2) * (vStar d) ^ 2 +
        (1 / 2 : ℝ) * ∑ j : Fin N, w j d * (vStar d - u j d + lam j d / w j d) ^ 2) =
      (1 / 2 : ℝ) * (alpha + ∑ j : Fin N, w j d) * (v d - vStar d) ^ 2 := by
    intro d
    have hexp : ∀ z : ℝ,
        ∑ j : Fin N, w j d * (z - u j d + lam j d / w j d) ^ 2 =
        (∑ j : Fin N, w j d) * z ^ 2 -
          2 * (∑ j : Fin N, (w j d * u j d - lam j d)) * z +
          ∑ j : Fin N, w j d * (-u j d + lam j d / w j d) ^ 2 := by
      intro z
      have hterm : ∀ j : Fin N,
          w j d * (z - u j d + lam j d / w j d) ^ 2 =
          w j d * z ^ 2 + (-2 * (w j d * u j d - lam j d) * z) +
            w j d * (-u j d + lam j d / w j d) ^ 2 := by
        intro j
        have hwd : w j d ≠ 0 := (hw j d).ne'
        field_simp [hwd]; ring
      calc ∑ j : Fin N, w j d * (z - u j d + lam j d / w j d) ^ 2
          = ∑ j : Fin N, (w j d * z ^ 2 + (-2 * (w j d * u j d - lam j d) * z) +
              w j d * (-u j d + lam j d / w j d) ^ 2) :=
            Finset.sum_congr rfl fun j _ ↦ hterm j
        _ = (∑ j : Fin N, w j d) * z ^ 2 -
              2 * (∑ j : Fin N, (w j d * u j d - lam j d)) * z +
              ∑ j : Fin N, w j d * (-u j d + lam j d / w j d) ^ 2 := by
            simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
            ring
    rw [hexp (v d), hexp (vStar d)]
    have hd_ne : alpha + ∑ j : Fin N, w j d ≠ 0 := (hdenom d).ne'
    have hvS : vStar d = (∑ j : Fin N, (w j d * u j d - lam j d)) /
        (alpha + ∑ j : Fin N, w j d) := rfl
    rw [hvS]
    field_simp [hd_ne]; ring
  have hsum_diff :
      ((alpha / 2) * ∑ d : Fin n, (v d) ^ 2 +
        (1 / 2 : ℝ) * ∑ d : Fin n, ∑ j : Fin N,
          w j d * (v d - u j d + lam j d / w j d) ^ 2) -
      ((alpha / 2) * ∑ d : Fin n, (vStar d) ^ 2 +
        (1 / 2 : ℝ) * ∑ d : Fin n, ∑ j : Fin N,
          w j d * (vStar d - u j d + lam j d / w j d) ^ 2) =
      ∑ d : Fin n, (1 / 2 : ℝ) * (alpha + ∑ j : Fin N, w j d) * (v d - vStar d) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun d _ ↦ hcoord d
  have hnn : 0 ≤ ∑ d : Fin n, (1 / 2 : ℝ) * (alpha + ∑ j : Fin N, w j d) *
      (v d - vStar d) ^ 2 :=
    Finset.sum_nonneg fun d _ ↦ mul_nonneg (by linarith [hdenom d]) (sq_nonneg _)
  linarith

end Denoising

/-! ### Section 5.4: Elastic Net Regression -/

section ElasticNet

variable {s m : ℕ}

/-- Local least-squares objective `f_j(u) = (1 / 2) ‖X u - y‖₂²`. -/
def leastSquaresLoss (X : Matrix (Fin s) (Fin m) ℝ) (y : Fin s → ℝ) (u : Fin m → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin s, ((X.mulVec u) i - y i) ^ 2

theorem leastSquaresLoss_def (X : Matrix (Fin s) (Fin m) ℝ) (y : Fin s → ℝ) (u : Fin m → ℝ) :
    leastSquaresLoss X y u = (1 / 2 : ℝ) * ∑ i : Fin s, ((X.mulVec u) i - y i) ^ 2 := by rfl

/-- Global elastic-net regularizer `g(v) = ρ₁ ‖v‖₁ + (ρ₂ / 2) ‖v‖₂²`. -/
def elasticNetReg (rho₁ rho₂ : ℝ) (v : Fin m → ℝ) : ℝ :=
  rho₁ * (∑ d : Fin m, |v d|) + (rho₂ / 2) * ∑ d : Fin m, (v d) ^ 2

theorem elasticNetReg_def (rho₁ rho₂ : ℝ) (v : Fin m → ℝ) :
    elasticNetReg rho₁ rho₂ v =
      rho₁ * (∑ d : Fin m, |v d|) + (rho₂ / 2) * ∑ d : Fin m, (v d) ^ 2 := by rfl

/-- Convexity of the local least-squares objective `leastSquaresLoss X y` on `ℝᵐ`. -/
theorem convexOn_leastSquaresLoss (X : Matrix (Fin s) (Fin m) ℝ) (y : Fin s → ℝ) :
    ConvexOn ℝ Set.univ (leastSquaresLoss X y) := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
  simp only [leastSquaresLoss]
  have hrow : ∀ i : Fin s,
      ((X.mulVec (a • u₁ + b • u₂)) i - y i) ^ 2 ≤
        a * ((X.mulVec u₁) i - y i) ^ 2 + b * ((X.mulVec u₂) i - y i) ^ 2 := by
    intro i
    have hmv : (X.mulVec (a • u₁ + b • u₂)) i - y i =
        a * ((X.mulVec u₁) i - y i) + b * ((X.mulVec u₂) i - y i) := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc a * (X.mulVec u₁) i + b * (X.mulVec u₂) i - y i
          = a * (X.mulVec u₁) i + b * (X.mulVec u₂) i - (a + b) * y i := by rw [hab, one_mul]
        _ = a * ((X.mulVec u₁) i - y i) + b * ((X.mulVec u₂) i - y i) := by ring
    rw [hmv]
    exact sq_convex_comb_le ha hb hab
  calc (1 / 2 : ℝ) * ∑ i : Fin s, ((X.mulVec (a • u₁ + b • u₂)) i - y i) ^ 2
      ≤ (1 / 2 : ℝ) * ∑ i : Fin s,
          (a * ((X.mulVec u₁) i - y i) ^ 2 + b * ((X.mulVec u₂) i - y i) ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hrow i) (by norm_num)
    _ = a * ((1 / 2 : ℝ) * ∑ i : Fin s, ((X.mulVec u₁) i - y i) ^ 2) +
        b * ((1 / 2 : ℝ) * ∑ i : Fin s, ((X.mulVec u₂) i - y i) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

/-- Convexity of the global elastic-net regularizer `elasticNetReg rho₁ rho₂` on `ℝᵐ` for
`ρ₁ ≥ 0` and `ρ₂ ≥ 0`. -/
theorem convexOn_elasticNetReg {rho₁ rho₂ : ℝ} (hrho₁ : 0 ≤ rho₁) (hrho₂ : 0 ≤ rho₂) :
    ConvexOn ℝ Set.univ (elasticNetReg (m := m) rho₁ rho₂) := by
  refine ⟨convex_univ, fun v₁ _ v₂ _ a b ha hb hab ↦ ?_⟩
  simp only [elasticNetReg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hl1 : ∑ d : Fin m, |a * v₁ d + b * v₂ d| ≤
      a * (∑ d : Fin m, |v₁ d|) + b * (∑ d : Fin m, |v₂ d|) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    calc |a * v₁ d + b * v₂ d|
        ≤ |a * v₁ d| + |b * v₂ d| := abs_add_le _ _
      _ = a * |v₁ d| + b * |v₂ d| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  have hl2 : ∑ d : Fin m, (a * v₁ d + b * v₂ d) ^ 2 ≤
      a * (∑ d : Fin m, (v₁ d) ^ 2) + b * (∑ d : Fin m, (v₂ d) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun d _ ↦ sq_convex_comb_le ha hb hab
  have h1 := mul_le_mul_of_nonneg_left hl1 hrho₁
  have h2 := mul_le_mul_of_nonneg_left hl2 (by linarith : 0 ≤ rho₂ / 2)
  linarith

end ElasticNet

/-! ### Section 5.5: Multinomial Logistic Regression -/

section MultinomialLogistic

variable {s m C : ℕ}

/-- Local multinomial logistic regression cross-entropy loss (Eq. (5.2)):
`f_j(u) = -∑_{i=1}^{n_j} ∑_{k=1}^C 1{y_i = k} log (exp(u_{j,k}ᵀ X_i) / ∑_{l=1}^C exp(u_{j,l}ᵀ X_i))`
stated on canonical `Finset.univ.softmax` for parameter vector `u : Fin C × Fin m → ℝ`, feature
vectors `X : Fin s → Fin m → ℝ`, and class labels `y : Fin s → Fin C`. -/
def multinomialLogisticLoss (X : Fin s → Fin m → ℝ) (y : Fin s → Fin C)
    (u : Fin C × Fin m → ℝ) : ℝ :=
  -∑ i : Fin s, ∑ k : Fin C,
    (if y i = k then (1 : ℝ) else 0) *
      Real.log (Finset.univ.softmax (fun l : Fin C ↦ ∑ d : Fin m, u (l, d) * X i d) k)

theorem multinomialLogisticLoss_def (X : Fin s → Fin m → ℝ) (y : Fin s → Fin C)
    (u : Fin C × Fin m → ℝ) :
    multinomialLogisticLoss X y u =
      -∑ i : Fin s, ∑ k : Fin C,
        (if y i = k then (1 : ℝ) else 0) *
          Real.log (Finset.univ.softmax (fun l : Fin C ↦ ∑ d : Fin m, u (l, d) * X i d) k) := by
  rfl

/-- Collapsing the class indicator sum reduces `multinomialLogisticLoss` to the negative sum of
observed-class log-softmax probabilities. -/
theorem multinomialLogisticLoss_eq_neg_sum_log_softmax
    (X : Fin s → Fin m → ℝ) (y : Fin s → Fin C) (u : Fin C × Fin m → ℝ) :
    multinomialLogisticLoss X y u =
      -∑ i : Fin s,
        Real.log (Finset.univ.softmax (fun l : Fin C ↦ ∑ d : Fin m, u (l, d) * X i d) (y i)) := by
  simp [multinomialLogisticLoss]

/-- Equivalence of `multinomialLogisticLoss` with the canonical `Finset.logSumExp` minus linear
score form `∑_i (log (∑_l exp(u_lᵀ X_i)) - u_{y_i}ᵀ X_i)` for `C > 0`. -/
theorem multinomialLogisticLoss_eq_sum_logSumExp_sub [NeZero C]
    (X : Fin s → Fin m → ℝ) (y : Fin s → Fin C) (u : Fin C × Fin m → ℝ) :
    multinomialLogisticLoss X y u =
      ∑ i : Fin s,
        (Finset.univ.logSumExp (fun l : Fin C ↦ ∑ d : Fin m, u (l, d) * X i d) -
          ∑ d : Fin m, u (y i, d) * X i d) := by
  rw [multinomialLogisticLoss_eq_neg_sum_log_softmax, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.log_softmax Finset.univ_nonempty]
  ring

/-- Convexity of `multinomialLogisticLoss X y` on `Fin C × Fin m → ℝ` (`C > 0`), proved via
`Finset.convexOn_univ_logSumExp`. -/
theorem convexOn_multinomialLogisticLoss [NeZero C] (X : Fin s → Fin m → ℝ)
    (y : Fin s → Fin C) :
    ConvexOn ℝ Set.univ (multinomialLogisticLoss X y) := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
  simp only [multinomialLogisticLoss_eq_sum_logSumExp_sub, smul_eq_mul]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let z₁ : Fin C → ℝ := fun l ↦ ∑ d : Fin m, u₁ (l, d) * X i d
  let z₂ : Fin C → ℝ := fun l ↦ ∑ d : Fin m, u₂ (l, d) * X i d
  have hz : (fun l : Fin C ↦ ∑ d : Fin m, (a • u₁ + b • u₂) (l, d) * X i d) =
      a • z₁ + b • z₂ := by
    ext l
    simp only [z₁, z₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ by ring
  have hlin : ∑ d : Fin m, (a • u₁ + b • u₂) (y i, d) * X i d =
      a * (∑ d : Fin m, u₁ (y i, d) * X i d) +
      b * (∑ d : Fin m, u₂ (y i, d) * X i d) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ by ring
  rw [hz, hlin]
  have hlse := (Finset.convexOn_univ_logSumExp (s := (Finset.univ : Finset (Fin C)))
    Finset.univ_nonempty).2 (Set.mem_univ z₁) (Set.mem_univ z₂) ha hb hab
  simp only [smul_eq_mul] at hlse
  linarith

/-- Global quadratic Tikhonov regularizer `g(v) = (1 / 2) ‖v‖₂²` on a finite-index real vector
space `ι → ℝ`. -/
def tikhonovReg {ι : Type*} [Fintype ι] (v : ι → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : ι, (v i) ^ 2

theorem tikhonovReg_def {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    tikhonovReg v = (1 / 2 : ℝ) * ∑ i : ι, (v i) ^ 2 := by rfl

/-- Convexity of `tikhonovReg` on any finite-index Euclidean space `ι → ℝ`. -/
theorem convexOn_tikhonovReg {ι : Type*} [Fintype ι] :
    ConvexOn ℝ Set.univ (tikhonovReg (ι := ι)) := by
  refine ⟨convex_univ, fun v₁ _ v₂ _ a b ha hb hab ↦ ?_⟩
  simp only [tikhonovReg, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc (1 / 2 : ℝ) * ∑ i : ι, (a * v₁ i + b * v₂ i) ^ 2
      ≤ (1 / 2 : ℝ) * ∑ i : ι, (a * (v₁ i) ^ 2 + b * (v₂ i) ^ 2) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun i _ ↦ sq_convex_comb_le ha hb hab) (by norm_num)
    _ = a * ((1 / 2 : ℝ) * ∑ i : ι, (v₁ i) ^ 2) +
        b * ((1 / 2 : ℝ) * ∑ i : ι, (v₂ i) ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

end MultinomialLogistic

/-! ### Section 5.6: Smoothed Soft-Margin Support Vector Machine -/

section SmoothedSVM

variable {s m : ℕ}

/-- Scalar smoothed hinge function `z ↦ (1 / 2) (z + √(ε² + z²))`. -/
def smoothedHinge (eps z : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (z + Real.sqrt (eps ^ 2 + z ^ 2))

theorem smoothedHinge_def (eps z : ℝ) :
    smoothedHinge eps z = (1 / 2 : ℝ) * (z + Real.sqrt (eps ^ 2 + z ^ 2)) := by rfl

/-- Convexity of `z ↦ √(ε² + z²)` on `ℝ` via Minkowski's inequality on `ℝ²`. -/
private lemma sqrt_add_sq_convex_comb (eps z₁ z₂ a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) :
    Real.sqrt (eps ^ 2 + (a * z₁ + b * z₂) ^ 2) ≤
      a * Real.sqrt (eps ^ 2 + z₁ ^ 2) + b * Real.sqrt (eps ^ 2 + z₂ ^ 2) := by
  set s₁ := Real.sqrt (eps ^ 2 + z₁ ^ 2)
  set s₂ := Real.sqrt (eps ^ 2 + z₂ ^ 2)
  have hs₁_nn : 0 ≤ s₁ := Real.sqrt_nonneg _
  have hs₂_nn : 0 ≤ s₂ := Real.sqrt_nonneg _
  have hrhs_nn : 0 ≤ a * s₁ + b * s₂ := add_nonneg (mul_nonneg ha hs₁_nn) (mul_nonneg hb hs₂_nn)
  have hs₁_sq : s₁ ^ 2 = eps ^ 2 + z₁ ^ 2 := Real.sq_sqrt (by positivity)
  have hs₂_sq : s₂ ^ 2 = eps ^ 2 + z₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hcs_sq : (eps ^ 2 + z₁ * z₂) ^ 2 ≤ (s₁ * s₂) ^ 2 := by
    rw [mul_pow, hs₁_sq, hs₂_sq]
    have hdiff : (eps ^ 2 + z₁ ^ 2) * (eps ^ 2 + z₂ ^ 2) - (eps ^ 2 + z₁ * z₂) ^ 2 =
        eps ^ 2 * (z₁ - z₂) ^ 2 := by ring
    have hnn : 0 ≤ eps ^ 2 * (z₁ - z₂) ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
    linarith
  have hcs : eps ^ 2 + z₁ * z₂ ≤ s₁ * s₂ :=
    (abs_le_of_sq_le_sq' hcs_sq (mul_nonneg hs₁_nn hs₂_nn)).2
  have hsq_le : eps ^ 2 + (a * z₁ + b * z₂) ^ 2 ≤ (a * s₁ + b * s₂) ^ 2 := by
    have heps : eps ^ 2 = (a + b) ^ 2 * eps ^ 2 := by rw [hab, one_pow, one_mul]
    calc eps ^ 2 + (a * z₁ + b * z₂) ^ 2
        = a ^ 2 * (eps ^ 2 + z₁ ^ 2) + b ^ 2 * (eps ^ 2 + z₂ ^ 2) +
            2 * a * b * (eps ^ 2 + z₁ * z₂) := by
          nth_rw 1 [heps]; ring
      _ ≤ a ^ 2 * s₁ ^ 2 + b ^ 2 * s₂ ^ 2 + 2 * a * b * (s₁ * s₂) := by
          rw [← hs₁_sq, ← hs₂_sq]
          nlinarith [mul_nonneg ha hb]
      _ = (a * s₁ + b * s₂) ^ 2 := by ring
  exact (Real.sqrt_le_iff).mpr ⟨hrhs_nn, hsq_le⟩

/-- Convexity of the scalar `smoothedHinge eps` on `ℝ` for every `ε ∈ ℝ`. -/
theorem convexOn_smoothedHinge (eps : ℝ) :
    ConvexOn ℝ Set.univ (smoothedHinge eps) := by
  refine ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smoothedHinge, smul_eq_mul]
  have hsqrt := sqrt_add_sq_convex_comb eps z₁ z₂ a b ha hb hab
  linarith

/-- Local smoothed soft-margin SVM loss (Eq. (5.3)):
`f_j(u) = (1 / s) ∑_{i=1}^s (1 / 2) (z_i + √(ε² + z_i²))` where `z_i = 1 - y_i (uᵀ X_i)`. -/
def smoothedSVMLoss (eps : ℝ) (X : Fin s → Fin m → ℝ) (y : Fin s → ℝ)
    (u : Fin m → ℝ) : ℝ :=
  (1 / (s : ℝ)) * ∑ i : Fin s,
    smoothedHinge eps (1 - y i * ∑ d : Fin m, u d * X i d)

theorem smoothedSVMLoss_def (eps : ℝ) (X : Fin s → Fin m → ℝ) (y : Fin s → ℝ)
    (u : Fin m → ℝ) :
    smoothedSVMLoss eps X y u =
      (1 / (s : ℝ)) * ∑ i : Fin s,
        smoothedHinge eps (1 - y i * ∑ d : Fin m, u d * X i d) := by rfl

/-- Convexity of `smoothedSVMLoss eps X y` on `ℝᵐ` for any nonempty sample batch (`s > 0`),
smoothing parameter `ε`, features `X`, and labels `y`. -/
theorem convexOn_smoothedSVMLoss [NeZero s] (eps : ℝ) (X : Fin s → Fin m → ℝ) (y : Fin s → ℝ) :
    ConvexOn ℝ Set.univ (smoothedSVMLoss eps X y) := by
  refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
  simp only [smoothedSVMLoss]
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (NeZero.pos s)
  have hs_nn : (0 : ℝ) ≤ 1 / (s : ℝ) := (div_pos one_pos hs_pos).le
  have hterm : ∀ i : Fin s,
      smoothedHinge eps (1 - y i * ∑ d : Fin m, (a • u₁ + b • u₂) d * X i d) ≤
        a * smoothedHinge eps (1 - y i * ∑ d : Fin m, u₁ d * X i d) +
        b * smoothedHinge eps (1 - y i * ∑ d : Fin m, u₂ d * X i d) := by
    intro i
    set z₁ := 1 - y i * ∑ d : Fin m, u₁ d * X i d
    set z₂ := 1 - y i * ∑ d : Fin m, u₂ d * X i d
    have haff : 1 - y i * ∑ d : Fin m, (a • u₁ + b • u₂) d * X i d = a * z₁ + b * z₂ := by
      simp only [z₁, z₂, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hsum : ∑ d : Fin m, (a * u₁ d + b * u₂ d) * X i d =
          a * (∑ d : Fin m, u₁ d * X i d) + b * (∑ d : Fin m, u₂ d * X i d) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d _ ↦ by ring
      rw [hsum]
      calc 1 - y i * (a * ∑ d : Fin m, u₁ d * X i d + b * ∑ d : Fin m, u₂ d * X i d)
          = (a + b) - y i * (a * ∑ d : Fin m, u₁ d * X i d + b * ∑ d : Fin m, u₂ d * X i d) := by
            rw [hab]
        _ = a * (1 - y i * ∑ d : Fin m, u₁ d * X i d) +
            b * (1 - y i * ∑ d : Fin m, u₂ d * X i d) := by ring
    rw [haff]
    simpa [smul_eq_mul] using
      (convexOn_smoothedHinge eps).2 (Set.mem_univ z₁) (Set.mem_univ z₂) ha hb hab
  calc (1 / (s : ℝ)) * ∑ i : Fin s,
        smoothedHinge eps (1 - y i * ∑ d : Fin m, (a • u₁ + b • u₂) d * X i d)
      ≤ (1 / (s : ℝ)) * ∑ i : Fin s,
          (a * smoothedHinge eps (1 - y i * ∑ d : Fin m, u₁ d * X i d) +
           b * smoothedHinge eps (1 - y i * ∑ d : Fin m, u₂ d * X i d)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i) hs_nn
    _ = a * ((1 / (s : ℝ)) * ∑ i : Fin s,
          smoothedHinge eps (1 - y i * ∑ d : Fin m, u₁ d * X i d)) +
        b * ((1 / (s : ℝ)) * ∑ i : Fin s,
          smoothedHinge eps (1 - y i * ∑ d : Fin m, u₂ d * X i d)) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring

end SmoothedSVM

/-! ### Joint Intended-Domain Non-Vacuity Instantiation of AUQ-ADMM -/

section Instantiation

/-- Concrete non-degenerate intended-domain witness (`N = 2` workers, `n = 2` features, rank `r = 1`
low-rank Hessian factors, restriction interval `[a₁, b₁] = [1/10, 1]`) jointly satisfying all
hypotheses of `IsAUQWeightSeq`, `tendsto_auq_step_diff_zero`, and `auq_ergodic_convergence_rate`
on a distributed least-squares + Tikhonov (`elasticNetReg 0 1`) consensus problem with non-constant
spatial UQ weights (`w 1 0 0 ≠ w 1 0 1`), strictly shrinking adaptive weights (`w 1 ≠ w 2`),
nontrivial optimal dual `yStar.lam ≠ 0`, and both convergence conclusions verified
simultaneously. -/
theorem exists_nontrivial_auqADMM_witness :
    ∃ (f : Fin 2 → (Fin 2 → ℝ) → ℝ) (g : (Fin 2 → ℝ) → ℝ)
      (a₁ b₁ : ℝ) (w : ℕ → Fin 2 → Fin 2 → ℝ)
      (y : ℕ → State (Fin 2) (Fin 2)) (yStar : State (Fin 2) (Fin 2)),
      0 < a₁ ∧ a₁ < b₁ ∧
      (∀ j, ConvexOn ℝ Set.univ (f j)) ∧
      ConvexOn ℝ Set.univ g ∧
      IsAUQWeightSeq a₁ b₁ w ∧
      (w 1 0 0 ≠ w 1 0 1) ∧
      (w 1 0 0 ≠ w 2 0 0) ∧
      (∀ k, IsConsensusADMMStep f g (w k) (y k) (y (k + 1))) ∧
      IsSaddleOptimal f g yStar ∧
      yStar.lam 0 0 ≠ 0 ∧
      y 0 ≠ yStar ∧
      Tendsto (fun k : ℕ ↦ metricSeminormSq (w k) (y (k + 1) - y k)) atTop (𝓝 0) ∧
      (∀ i : ℕ, 0 < i →
        let yBar := avgState (fun k ↦ tildeState (w k) (y k) (y (k + 1))) i
        totalObj f g yBar.u yBar.v - totalObj f g yStar.u yStar.v +
            stateInner (yBar - yStar) (viOperator yBar) ≤
          (metricSeminormSq (w 0) (yStar - y 0) +
            auqConvergenceConst a₁ b₁ * metricSeminormSq (w 0) (yStar - y 1)) /
            (2 * (i : ℝ))) := by
  let a₁ : ℝ := 1 / 10
  let b₁ : ℝ := 1
  let targets : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![-1, 2]]
  let f : Fin 2 → (Fin 2 → ℝ) → ℝ :=
    fun j ↦ leastSquaresLoss (1 : Matrix (Fin 2) (Fin 2) ℝ) (targets j)
  let g : (Fin 2 → ℝ) → ℝ := elasticNetReg 0 1
  let V : ℕ → Fin 2 → Matrix (Fin 2) (Fin 1) ℝ := fun _ j ↦
    if j = 0 then Matrix.of ![![1], ![0]] else Matrix.of ![![0], ![1]]
  let dEig : ℕ → Fin 2 → Fin 1 → ℝ := fun _ _ _ ↦ 1
  let w : ℕ → Fin 2 → Fin 2 → ℝ := auqWeightSeq a₁ b₁ V dEig
  let yStar : State (Fin 2) (Fin 2) :=
    ⟨fun _ ↦ ![0, 2 / 3], ![0, 2 / 3], ![![-1, 2 / 3], ![1, -4 / 3]]⟩
  let stepFn : ℕ → State (Fin 2) (Fin 2) → State (Fin 2) (Fin 2) := fun k st ↦
    let uNext : Fin 2 → Fin 2 → ℝ := fun j d ↦
      (targets j d + w k j d * st.v d + st.lam j d) / (1 + w k j d)
    let vNext : Fin 2 → ℝ := denoisingWeightedVUpdate 1 (w k) uNext st.lam
    let lamNext : Fin 2 → Fin 2 → ℝ := fun j d ↦
      st.lam j d + w k j d * (vNext d - uNext j d)
    ⟨uNext, vNext, lamNext⟩
  let y : ℕ → State (Fin 2) (Fin 2) :=
    fun k ↦ Nat.rec (0 : State (Fin 2) (Fin 2)) (fun m st ↦ stepFn m st) k
  have ha₁ : 0 < a₁ := by norm_num [a₁]
  have hab_lt : a₁ < b₁ := by norm_num [a₁, b₁]
  have hab : a₁ ≤ b₁ := hab_lt.le
  have hf_conv : ∀ j, ConvexOn ℝ Set.univ (f j) :=
    fun j ↦ convexOn_leastSquaresLoss 1 (targets j)
  have hg_conv : ConvexOn ℝ Set.univ g := convexOn_elasticNetReg le_rfl zero_le_one
  have hw_auq : IsAUQWeightSeq a₁ b₁ w := isAUQWeightSeq_auqWeightSeq ha₁ hab V dEig
  have hw_pos : ∀ k j d, 0 < w k j d := hw_auq.pos ha₁
  have hf_eq : ∀ j u, f j u = (1 / 2 : ℝ) * ∑ d : Fin 2, (u d - targets j d) ^ 2 := by
    intro j u
    simp [f, leastSquaresLoss, Matrix.one_mulVec]
  have hg_eq : ∀ v, g v = denoisingGlobalReg 1 v := by
    intro v
    simp [g, elasticNetReg, denoisingGlobalReg]
  have hstep : ∀ k, IsConsensusADMMStep f g (w k) (y k) (y (k + 1)) := by
    intro k
    refine ⟨?_, ?_, ?_⟩
    · intro j u _
      change uSubproblemObj (f j) (w k j) (y k).v ((y k).lam j) ((stepFn k (y k)).u j) ≤
        uSubproblemObj (f j) (w k j) (y k).v ((y k).lam j) u
      simp only [uSubproblemObj_def, hf_eq, stepFn]
      have hdiff : ∀ d : Fin 2,
          (1 / 2 : ℝ) * (u d - targets j d) ^ 2 +
            (1 / 2 : ℝ) * (w k j d * ((y k).v d - u d + (y k).lam j d / w k j d) ^ 2) -
          ((1 / 2 : ℝ) * (((targets j d + w k j d * (y k).v d + (y k).lam j d) /
              (1 + w k j d)) - targets j d) ^ 2 +
            (1 / 2 : ℝ) * (w k j d * ((y k).v d -
              (targets j d + w k j d * (y k).v d + (y k).lam j d) / (1 + w k j d) +
              (y k).lam j d / w k j d) ^ 2)) =
          (1 / 2 : ℝ) * (1 + w k j d) *
            (u d - (targets j d + w k j d * (y k).v d + (y k).lam j d) / (1 + w k j d)) ^ 2 := by
        intro d
        have hwd : w k j d ≠ 0 := (hw_pos k j d).ne'
        have h1w : 1 + w k j d ≠ 0 := by linarith [hw_pos k j d]
        field_simp [hwd, h1w]; ring
      have hnn : 0 ≤ ∑ d : Fin 2, (1 / 2 : ℝ) * (1 + w k j d) *
          (u d - (targets j d + w k j d * (y k).v d + (y k).lam j d) / (1 + w k j d)) ^ 2 :=
        Finset.sum_nonneg fun d _ ↦ mul_nonneg (by linarith [hw_pos k j d]) (sq_nonneg _)
      have hsum_eq :
          ((1 / 2 : ℝ) * ∑ d : Fin 2, (u d - targets j d) ^ 2 +
            (1 / 2 : ℝ) * ∑ d : Fin 2,
              w k j d * ((y k).v d - u d + (y k).lam j d / w k j d) ^ 2) -
          ((1 / 2 : ℝ) * ∑ d : Fin 2,
              (((targets j d + w k j d * (y k).v d + (y k).lam j d) /
                (1 + w k j d)) - targets j d) ^ 2 +
            (1 / 2 : ℝ) * ∑ d : Fin 2, w k j d * ((y k).v d -
              (targets j d + w k j d * (y k).v d + (y k).lam j d) / (1 + w k j d) +
              (y k).lam j d / w k j d) ^ 2) =
          ∑ d : Fin 2, (1 / 2 : ℝ) * (1 + w k j d) *
            (u d - (targets j d + w k j d * (y k).v d + (y k).lam j d) / (1 + w k j d)) ^ 2 := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun d _ ↦ hdiff d
      linarith
    · have hg_fun : g = denoisingGlobalReg 1 := funext hg_eq
      rw [hg_fun]
      exact isMinOn_denoisingWeightedVUpdate (hw_pos k)
        (fun d ↦ by
          have : 0 ≤ ∑ j : Fin 2, w k j d := Finset.sum_nonneg fun j _ ↦ (hw_pos k j d).le
          linarith)
        (stepFn k (y k)).u (y k).lam
    · intro j d; rfl
  have hopt : IsSaddleOptimal f g yStar := by
    refine ⟨fun _ _ ↦ rfl, ?_, ?_⟩
    · intro j u
      rw [hf_eq j (yStar.u j), hf_eq j u]
      fin_cases j
      · change (1 / 2 : ℝ) * ∑ d : Fin 2, (yStar.u 0 d - targets 0 d) ^ 2 +
            ∑ d : Fin 2, yStar.lam 0 d * (u d - yStar.u 0 d) ≤
          (1 / 2 : ℝ) * ∑ d : Fin 2, (u d - targets 0 d) ^ 2
        simp only [yStar, targets, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        nlinarith [sq_nonneg (u 0), sq_nonneg (u 1 - 2 / 3)]
      · change (1 / 2 : ℝ) * ∑ d : Fin 2, (yStar.u 1 d - targets 1 d) ^ 2 +
            ∑ d : Fin 2, yStar.lam 1 d * (u d - yStar.u 1 d) ≤
          (1 / 2 : ℝ) * ∑ d : Fin 2, (u d - targets 1 d) ^ 2
        simp only [yStar, targets, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        nlinarith [sq_nonneg (u 0), sq_nonneg (u 1 - 2 / 3)]
    · intro v
      rw [hg_eq yStar.v, hg_eq v]
      simp only [denoisingGlobalReg, yStar, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      nlinarith [sq_nonneg (v 0), sq_nonneg (v 1 - 2 / 3)]
  have hdiag0 : ∀ k, lowRankDiag (V k 0) (dEig k 0) = ![1, 0] := by
    intro k
    ext i
    fin_cases i <;> simp [V, dEig, lowRankDiag_apply]
  have hw_vals : ∀ k ≥ 1, w k 0 0 = intervalUpper a₁ b₁ k ∧ w k 0 1 = a₁ := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [show 1 + m = m + 1 by omega]
    dsimp only [w]
    rw [auqWeightSeq_succ, uqWeightDiag_def, hdiag0 (m + 1)]
    have himg : Finset.univ.image (![1, 0] : Fin 2 → ℝ) = {1, 0} := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Fin.exists_fin_two, Fin.isValue,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Finset.mem_insert,
        Finset.mem_singleton]
      tauto
    have hmax : (Finset.univ.image (![1, 0] : Fin 2 → ℝ)).max'
        (Finset.univ_nonempty.image _) = 1 := by
      simp [himg]
    have hmin : (Finset.univ.image (![1, 0] : Fin 2 → ℝ)).min'
        (Finset.univ_nonempty.image _) = 0 := by
      simp [himg]
    simp only [affineScale_def, hmax, hmin, intervalLower_apply]
    norm_num
  have hw_spatial_ne : w 1 0 0 ≠ w 1 0 1 := by
    rw [(hw_vals 1 le_rfl).1, (hw_vals 1 le_rfl).2, intervalUpper_one]
    norm_num [a₁, b₁]
  have hw_temporal_ne : w 1 0 0 ≠ w 2 0 0 := by
    rw [(hw_vals 1 le_rfl).1, (hw_vals 2 (by omega)).1, intervalUpper_one,
      intervalUpper_eq_add_div_sq ha₁.ne' b₁ (by omega : 1 ≤ 2)]
    norm_num [a₁, b₁]
  have hy0_ne : y 0 ≠ yStar := by
    intro heq
    have hlam : (y 0).lam 0 0 = yStar.lam 0 0 := by rw [heq]
    norm_num [y, yStar] at hlam
  refine ⟨f, g, a₁, b₁, w, y, yStar, ha₁, hab_lt, hf_conv, hg_conv, hw_auq,
    hw_spatial_ne, hw_temporal_ne, hstep, hopt, by norm_num [yStar], hy0_ne,
    tendsto_auq_step_diff_zero hf_conv hg_conv ha₁ hab hw_auq hstep hopt,
    fun i hi ↦ auq_ergodic_convergence_rate hf_conv hg_conv ha₁ hab hw_auq hstep hopt hi⟩

end Instantiation

end Papers.arxiv_2109_01089
