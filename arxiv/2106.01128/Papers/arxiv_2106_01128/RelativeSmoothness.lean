module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meyer Scetbon, Gabriel Peyré, Marco Cuturi,
   "Linear-Time Gromov Wasserstein Distances using Low Rank Couplings and Costs",
   arXiv:2106.01128, https://arxiv.org/abs/2106.01128. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2106_01128.EntropyAndNorms
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proposition 4 and Relative Smoothness of the Low-Rank GW Objective

This module formalizes Proposition 4 (Appendix A.2, L1031–1144) and establishes `L_{ε,α}`-relative
smoothness of `F_ε` and `𝒬_{A,B} - ε H` with respect to negative joint entropy `H_neg` on
`𝒞₊(a, b, r, α)`.

## Main results

* `norm_gradGwObjF_zero_sub_le`: Euclidean Lipschitz continuity
  `‖∇ F_0(ξ₁) - ∇ F_0(ξ₂)‖ ≤ L_α ‖ξ₁ - ξ₂‖` on `𝒞(a, b, r, α)` (with constant `√560 ≤ 27`).
* `prop_grad_lipschitz_rel_entropy`: **Proposition 4 (Appendix A.2, L1031–1036, repaired RHS
  `∇ H_neg`)**, `‖∇ F_ε(ξ₁) - ∇ F_ε(ξ₂)‖ ≤ L_{ε,α} ‖∇ H_neg(ξ₁) - ∇ H_neg(ξ₂)‖`.
* `descent_lemma_of_hasGradientAt_lipschitz`: Euclidean descent lemma on any convex set.
* `gwObjF_relSmooth_step`, `gwObjF_isRelativelySmooth`, `gwFullObj_isRelativelySmooth`:
  `L_{ε,α}`-relative smoothness of `F_ε` and `𝒬_{A,B} - ε H` w.r.t. `H_neg`.
-/

public section

open scoped Matrix BigOperators RealInnerProductSpace
open Cslib.MachineLearning.OnlineLearning.OCO

namespace Papers.arxiv_2106_01128

universe u

section Proposition4

variable {n m r : Type u} [Fintype n] [Fintype m] [Fintype r]

/-- Helper bound `‖1/g₁ - 1/g₂‖₂ ≤ ‖g₁ - g₂‖₂ / α²` for `g₁, g₂ ≥ α > 0`
(Appendix A.2, L1088). -/
private theorem sqrt_sum_inv_sub_inv_sq_le {g₁ g₂ : r → ℝ} {α : ℝ} (hα : 0 < α)
    (h₁ : ∀ k, α ≤ g₁ k) (h₂ : ∀ k, α ≤ g₂ k) :
    Real.sqrt (∑ k, ((g₁ k)⁻¹ - (g₂ k)⁻¹) ^ 2) ≤ Real.sqrt (∑ k, (g₁ k - g₂ k) ^ 2) / α ^ 2 := by
  have hpt : ∀ k, ((g₁ k)⁻¹ - (g₂ k)⁻¹) ^ 2 ≤ (g₁ k - g₂ k) ^ 2 / α ^ 4 := by
    intro k
    have hg1 : 0 < g₁ k := hα.trans_le (h₁ k)
    have hg2 : 0 < g₂ k := hα.trans_le (h₂ k)
    have hdiff : (g₁ k)⁻¹ - (g₂ k)⁻¹ = (g₂ k - g₁ k) / (g₁ k * g₂ k) := by
      field_simp [hg1.ne', hg2.ne']
    rw [hdiff, div_pow, show (g₂ k - g₁ k) ^ 2 = (g₁ k - g₂ k) ^ 2 by ring]
    have hden : α ^ 4 ≤ (g₁ k * g₂ k) ^ 2 := by
      have h12 : α ^ 2 ≤ g₁ k * g₂ k := by nlinarith [h₁ k, h₂ k]
      nlinarith [sq_nonneg α, h12]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hden
  have hsum : ∑ k, ((g₁ k)⁻¹ - (g₂ k)⁻¹) ^ 2 ≤ (∑ k, (g₁ k - g₂ k) ^ 2) / α ^ 4 := by
    rw [Finset.sum_div]
    exact Finset.sum_le_sum fun k _ ↦ hpt k
  calc
    Real.sqrt (∑ k, ((g₁ k)⁻¹ - (g₂ k)⁻¹) ^ 2)
        ≤ Real.sqrt ((∑ k, (g₁ k - g₂ k) ^ 2) / α ^ 4) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (∑ k, (g₁ k - g₂ k) ^ 2) / Real.sqrt (α ^ 4) :=
      Real.sqrt_div (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
    _ = Real.sqrt (∑ k, (g₁ k - g₂ k) ^ 2) / α ^ 2 := by
      have : Real.sqrt (α ^ 4) = α ^ 2 := by
        rw [show α ^ 4 = (α ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg α)]
      rw [this]

/-- Helper bound `‖1/g₁² - 1/g₂²‖₂ ≤ 2 ‖g₁ - g₂‖₂ / α³` for `g₁, g₂ ≥ α > 0`
(Appendix A.2, L1115). -/
private theorem sqrt_sum_inv_sq_sub_inv_sq_le {g₁ g₂ : r → ℝ} {α : ℝ} (hα : 0 < α)
    (h₁ : ∀ k, α ≤ g₁ k) (h₂ : ∀ k, α ≤ g₂ k) :
    Real.sqrt (∑ k, ((g₁ k)⁻¹ ^ 2 - (g₂ k)⁻¹ ^ 2) ^ 2) ≤
      2 * Real.sqrt (∑ k, (g₁ k - g₂ k) ^ 2) / α ^ 3 := by
  have hpt : ∀ k, ((g₁ k)⁻¹ ^ 2 - (g₂ k)⁻¹ ^ 2) ^ 2 ≤ 4 * (g₁ k - g₂ k) ^ 2 / α ^ 6 := by
    intro k
    have hg1 : 0 < g₁ k := hα.trans_le (h₁ k)
    have hg2 : 0 < g₂ k := hα.trans_le (h₂ k)
    have hpos_sum : 0 < (g₁ k * g₂ k ^ 2)⁻¹ + (g₁ k ^ 2 * g₂ k)⁻¹ :=
      add_pos (inv_pos.mpr (mul_pos hg1 (sq_pos_of_pos hg2)))
        (inv_pos.mpr (mul_pos (sq_pos_of_pos hg1) hg2))
    have hdiff :
        |(g₁ k)⁻¹ ^ 2 - (g₂ k)⁻¹ ^ 2| =
          |g₁ k - g₂ k| * ((g₁ k * g₂ k ^ 2)⁻¹ + (g₁ k ^ 2 * g₂ k)⁻¹) := by
      have heq :
          (g₁ k)⁻¹ ^ 2 - (g₂ k)⁻¹ ^ 2 =
            -(g₁ k - g₂ k) * ((g₁ k * g₂ k ^ 2)⁻¹ + (g₁ k ^ 2 * g₂ k)⁻¹) := by
        field_simp [hg1.ne', hg2.ne']
        ring
      rw [heq, abs_mul, abs_neg, abs_of_pos hpos_sum]
    have hfac : (g₁ k * g₂ k ^ 2)⁻¹ + (g₁ k ^ 2 * g₂ k)⁻¹ ≤ 2 / α ^ 3 := by
      have ha3 : 0 < α ^ 3 := by positivity
      have h1 : (g₁ k * g₂ k ^ 2)⁻¹ ≤ (α ^ 3)⁻¹ := by
        refine inv_anti₀ ha3 ?_
        have h2sq : α ^ 2 ≤ g₂ k ^ 2 := by nlinarith [h₂ k]
        nlinarith [h₁ k, h2sq]
      have h2 : (g₁ k ^ 2 * g₂ k)⁻¹ ≤ (α ^ 3)⁻¹ := by
        refine inv_anti₀ ha3 ?_
        have h1sq : α ^ 2 ≤ g₁ k ^ 2 := by nlinarith [h₁ k]
        nlinarith [h₂ k, h1sq]
      linarith [show 2 / α ^ 3 = (α ^ 3)⁻¹ + (α ^ 3)⁻¹ by ring]
    have habs : |(g₁ k)⁻¹ ^ 2 - (g₂ k)⁻¹ ^ 2| ≤ 2 * |g₁ k - g₂ k| / α ^ 3 := by
      rw [hdiff]
      calc
        |g₁ k - g₂ k| * ((g₁ k * g₂ k ^ 2)⁻¹ + (g₁ k ^ 2 * g₂ k)⁻¹)
            ≤ |g₁ k - g₂ k| * (2 / α ^ 3) := mul_le_mul_of_nonneg_left hfac (abs_nonneg _)
        _ = 2 * |g₁ k - g₂ k| / α ^ 3 := by ring
    have hsq := pow_le_pow_left₀ (abs_nonneg _) habs 2
    rw [sq_abs, div_pow, mul_pow, sq_abs] at hsq
    convert hsq using 1
    ring
  have hsum :
      ∑ k, ((g₁ k)⁻¹ ^ 2 - (g₂ k)⁻¹ ^ 2) ^ 2 ≤ 4 * (∑ k, (g₁ k - g₂ k) ^ 2) / α ^ 6 := by
    rw [Finset.mul_sum, Finset.sum_div]
    exact Finset.sum_le_sum fun k _ ↦ hpt k
  calc
    Real.sqrt (∑ k, ((g₁ k)⁻¹ ^ 2 - (g₂ k)⁻¹ ^ 2) ^ 2)
        ≤ Real.sqrt (4 * (∑ k, (g₁ k - g₂ k) ^ 2) / α ^ 6) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (4 * (∑ k, (g₁ k - g₂ k) ^ 2)) / Real.sqrt (α ^ 6) :=
      Real.sqrt_div (by positivity) _
    _ = 2 * Real.sqrt (∑ k, (g₁ k - g₂ k) ^ 2) / α ^ 3 := by
      have h4 : Real.sqrt (4 * ∑ k, (g₁ k - g₂ k) ^ 2) =
          2 * Real.sqrt (∑ k, (g₁ k - g₂ k) ^ 2) := by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      have ha6 : Real.sqrt (α ^ 6) = α ^ 3 := by
        rw [show α ^ 6 = (α ^ 3) ^ 2 by ring, Real.sqrt_sq (by positivity)]
      rw [h4, ha6]

/-- Bound on `‖R₁ diag(1/g₁) - R₂ diag(1/g₂)‖_F` (Appendix A.2, L1071). -/
private theorem frobNorm_R_diag_sub_le [DecidableEq r] {a : n → ℝ} {b : m → ℝ} {α : ℝ}
    (hb : b ∈ Simplex m) (hα : 0 < α)
    {ξ₁ ξ₂ : LowRankFactor n m r}
    (h₁ : ξ₁ ∈ feasibleCAlpha a b α) (h₂ : ξ₂ ∈ feasibleCAlpha a b α) :
    frobNorm (ξ₁.R * Matrix.diagonal (fun k ↦ (ξ₁.g k)⁻¹) -
        ξ₂.R * Matrix.diagonal (fun k ↦ (ξ₂.g k)⁻¹)) ≤
      frobNorm (ξ₁.R - ξ₂.R) / α + Real.sqrt (∑ k, (ξ₁.g k - ξ₂.g k) ^ 2) / α ^ 2 := by
  have h₁m := mem_feasibleCAlpha_iff.mp h₁
  have h₂m := mem_feasibleCAlpha_iff.mp h₂
  have h₂C := feasibleCAlpha_subset_feasibleC a b α h₂
  have hR2_le : spectralNorm ξ₂.R ≤ 1 :=
    (spectralNorm_le_frobNorm ξ₂.R).trans
      (frobNorm_le_one_of_nonneg_sum_one (mem_feasibleC_iff.mp h₂C).2.1 (feasibleC_sum_R hb h₂C))
  have hD1_le : spectralNorm (Matrix.diagonal fun k ↦ (ξ₁.g k)⁻¹) ≤ α⁻¹ := by
    refine spectralNorm_diagonal_le (inv_nonneg.mpr hα.le) fun k ↦ ?_
    rw [abs_of_pos (inv_pos.mpr (hα.trans_le (h₁m.2 k)))]
    exact inv_anti₀ hα (h₁m.2 k)
  have hsplit :
      ξ₁.R * Matrix.diagonal (fun k ↦ (ξ₁.g k)⁻¹) -
        ξ₂.R * Matrix.diagonal (fun k ↦ (ξ₂.g k)⁻¹) =
      (ξ₁.R - ξ₂.R) * Matrix.diagonal (fun k ↦ (ξ₁.g k)⁻¹) +
        ξ₂.R * Matrix.diagonal (fun k ↦ (ξ₁.g k)⁻¹ - (ξ₂.g k)⁻¹) := by
    rw [Matrix.sub_mul, ← Matrix.diagonal_sub, Matrix.mul_sub]
    abel
  rw [hsplit]
  have hterm1 :
      frobNorm ((ξ₁.R - ξ₂.R) * Matrix.diagonal (fun k ↦ (ξ₁.g k)⁻¹)) ≤
        frobNorm (ξ₁.R - ξ₂.R) / α := by
    calc
      frobNorm ((ξ₁.R - ξ₂.R) * Matrix.diagonal (fun k ↦ (ξ₁.g k)⁻¹))
          ≤ frobNorm (ξ₁.R - ξ₂.R) * spectralNorm (Matrix.diagonal fun k ↦ (ξ₁.g k)⁻¹) :=
        frobNorm_mul_le_frobNorm_mul_spectralNorm _ _
      _ ≤ frobNorm (ξ₁.R - ξ₂.R) * α⁻¹ :=
        mul_le_mul_of_nonneg_left hD1_le (frobNorm_nonneg _)
      _ = frobNorm (ξ₁.R - ξ₂.R) / α := (div_eq_mul_inv _ _).symm
  have hterm2 :
      frobNorm (ξ₂.R * Matrix.diagonal (fun k ↦ (ξ₁.g k)⁻¹ - (ξ₂.g k)⁻¹)) ≤
        Real.sqrt (∑ k, (ξ₁.g k - ξ₂.g k) ^ 2) / α ^ 2 := by
    calc
      frobNorm (ξ₂.R * Matrix.diagonal (fun k ↦ (ξ₁.g k)⁻¹ - (ξ₂.g k)⁻¹))
          ≤ spectralNorm ξ₂.R * frobNorm (Matrix.diagonal fun k ↦ (ξ₁.g k)⁻¹ - (ξ₂.g k)⁻¹) :=
        frobNorm_mul_le_spectralNorm_mul_frobNorm _ _
      _ ≤ 1 * frobNorm (Matrix.diagonal fun k ↦ (ξ₁.g k)⁻¹ - (ξ₂.g k)⁻¹) :=
        mul_le_mul_of_nonneg_right hR2_le (frobNorm_nonneg _)
      _ = Real.sqrt (∑ k, ((ξ₁.g k)⁻¹ - (ξ₂.g k)⁻¹) ^ 2) := by
        rw [one_mul, frobNorm_diagonal]
      _ ≤ Real.sqrt (∑ k, (ξ₁.g k - ξ₂.g k) ^ 2) / α ^ 2 :=
        sqrt_sum_inv_sub_inv_sq_le hα h₁m.2 h₂m.2
  exact (frobNorm_add_le _ _).trans (add_le_add hterm1 hterm2)

/-- Bound on `‖P₁ - P₂‖_F` (Appendix A.2, L1070). -/
private theorem frobNorm_coupling_sub_le [DecidableEq r] {a : n → ℝ} {b : m → ℝ} {α : ℝ}
    (ha : a ∈ Simplex n) (hb : b ∈ Simplex m) (hα : 0 < α)
    {ξ₁ ξ₂ : LowRankFactor n m r}
    (h₁ : ξ₁ ∈ feasibleCAlpha a b α) (h₂ : ξ₂ ∈ feasibleCAlpha a b α) :
    frobNorm (ξ₁.coupling - ξ₂.coupling) ≤
      frobNorm (ξ₁.Q - ξ₂.Q) / α + frobNorm (ξ₁.R - ξ₂.R) / α +
        Real.sqrt (∑ k, (ξ₁.g k - ξ₂.g k) ^ 2) / α ^ 2 := by
  classical
  have h₁m := mem_feasibleCAlpha_iff.mp h₁
  have h₁C := feasibleCAlpha_subset_feasibleC a b α h₁
  have h₂C := feasibleCAlpha_subset_feasibleC a b α h₂
  have hQ2_le : spectralNorm ξ₂.Q ≤ 1 :=
    (spectralNorm_le_frobNorm ξ₂.Q).trans
      (frobNorm_le_one_of_nonneg_sum_one (mem_feasibleC_iff.mp h₂C).1 (feasibleC_sum_Q ha h₂C))
  have hR1T_le : spectralNorm ξ₁.Rᵀ ≤ 1 := by
    rw [spectralNorm_transpose]
    exact (spectralNorm_le_frobNorm ξ₁.R).trans
      (frobNorm_le_one_of_nonneg_sum_one (mem_feasibleC_iff.mp h₁C).2.1 (feasibleC_sum_R hb h₁C))
  have hD1_le : spectralNorm (Matrix.diagonal fun k ↦ (ξ₁.g k)⁻¹) ≤ α⁻¹ := by
    refine spectralNorm_diagonal_le (inv_nonneg.mpr hα.le) fun k ↦ ?_
    rw [abs_of_pos (inv_pos.mpr (hα.trans_le (h₁m.2 k)))]
    exact inv_anti₀ hα (h₁m.2 k)
  have hsplit :
      ξ₁.coupling - ξ₂.coupling =
        (ξ₁.Q - ξ₂.Q) * Matrix.diagonal (fun k ↦ (ξ₁.g k)⁻¹) * ξ₁.Rᵀ +
          ξ₂.Q * (ξ₁.R * Matrix.diagonal (fun k ↦ (ξ₁.g k)⁻¹) -
            ξ₂.R * Matrix.diagonal (fun k ↦ (ξ₂.g k)⁻¹))ᵀ := by
    simp only [LowRankFactor.coupling_eq_mul, Matrix.transpose_sub, Matrix.transpose_mul,
      Matrix.diagonal_transpose, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  rw [hsplit]
  have hterm1 :
      frobNorm ((ξ₁.Q - ξ₂.Q) * Matrix.diagonal (fun k ↦ (ξ₁.g k)⁻¹) * ξ₁.Rᵀ) ≤
        frobNorm (ξ₁.Q - ξ₂.Q) / α := by
    calc
      frobNorm ((ξ₁.Q - ξ₂.Q) * Matrix.diagonal (fun k ↦ (ξ₁.g k)⁻¹) * ξ₁.Rᵀ)
          ≤ frobNorm ((ξ₁.Q - ξ₂.Q) * Matrix.diagonal (fun k ↦ (ξ₁.g k)⁻¹)) * spectralNorm ξ₁.Rᵀ :=
        frobNorm_mul_le_frobNorm_mul_spectralNorm _ _
      _ ≤ (frobNorm (ξ₁.Q - ξ₂.Q) * spectralNorm (Matrix.diagonal fun k ↦ (ξ₁.g k)⁻¹)) * 1 := by
        refine mul_le_mul (frobNorm_mul_le_frobNorm_mul_spectralNorm _ _) hR1T_le
          (spectralNorm_nonneg _) (mul_nonneg (frobNorm_nonneg _) (spectralNorm_nonneg _))
      _ ≤ frobNorm (ξ₁.Q - ξ₂.Q) * α⁻¹ := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left hD1_le (frobNorm_nonneg _)
      _ = frobNorm (ξ₁.Q - ξ₂.Q) / α := (div_eq_mul_inv _ _).symm
  have hterm2 :
      frobNorm (ξ₂.Q * (ξ₁.R * Matrix.diagonal (fun k ↦ (ξ₁.g k)⁻¹) -
          ξ₂.R * Matrix.diagonal (fun k ↦ (ξ₂.g k)⁻¹))ᵀ) ≤
        frobNorm (ξ₁.R - ξ₂.R) / α + Real.sqrt (∑ k, (ξ₁.g k - ξ₂.g k) ^ 2) / α ^ 2 := by
    calc
      frobNorm (ξ₂.Q * (ξ₁.R * Matrix.diagonal (fun k ↦ (ξ₁.g k)⁻¹) -
            ξ₂.R * Matrix.diagonal (fun k ↦ (ξ₂.g k)⁻¹))ᵀ)
          ≤ spectralNorm ξ₂.Q *
              frobNorm (ξ₁.R * Matrix.diagonal (fun k ↦ (ξ₁.g k)⁻¹) -
                ξ₂.R * Matrix.diagonal (fun k ↦ (ξ₂.g k)⁻¹))ᵀ :=
        frobNorm_mul_le_spectralNorm_mul_frobNorm _ _
      _ ≤ 1 * frobNorm (ξ₁.R * Matrix.diagonal (fun k ↦ (ξ₁.g k)⁻¹) -
            ξ₂.R * Matrix.diagonal (fun k ↦ (ξ₂.g k)⁻¹)) := by
        rw [frobNorm_transpose]
        exact mul_le_mul_of_nonneg_right hQ2_le (frobNorm_nonneg _)
      _ ≤ frobNorm (ξ₁.R - ξ₂.R) / α + Real.sqrt (∑ k, (ξ₁.g k - ξ₂.g k) ^ 2) / α ^ 2 := by
        rw [one_mul]
        exact frobNorm_R_diag_sub_le hb hα h₁ h₂
  linarith [frobNorm_add_le
    ((ξ₁.Q - ξ₂.Q) * Matrix.diagonal (fun k ↦ (ξ₁.g k)⁻¹) * ξ₁.Rᵀ)
    (ξ₂.Q * (ξ₁.R * Matrix.diagonal (fun k ↦ (ξ₁.g k)⁻¹) -
      ξ₂.R * Matrix.diagonal (fun k ↦ (ξ₂.g k)⁻¹))ᵀ)]

variable [DecidableEq n] [DecidableEq m] [DecidableEq r]

/-- Component bound on `‖∇_Q F_0(ξ₁) - ∇_Q F_0(ξ₂)‖_F` (Appendix A.2, L1092–1094). -/
private theorem frobNorm_gradQ_zero_sub_le {a : n → ℝ} {b : m → ℝ} {α : ℝ}
    (ha : a ∈ Simplex n) (hb : b ∈ Simplex m) (hα : 0 < α)
    (A : Matrix n n ℝ) (B : Matrix m m ℝ)
    {ξ₁ ξ₂ : LowRankFactor n m r}
    (h₁ : ξ₁ ∈ feasibleCAlpha a b α) (h₂ : ξ₂ ∈ feasibleCAlpha a b α) :
    frobNorm ((gradGwObjF A B 0 ξ₁).Q - (gradGwObjF A B 0 ξ₂).Q) ≤
      4 * (spectralNorm A * spectralNorm B) *
        (frobNorm (ξ₁.Q - ξ₂.Q) / α ^ 2 +
          (1 / α ^ 2 + 1 / α) * frobNorm (ξ₁.R - ξ₂.R) +
          (1 / α ^ 3 + 1 / α ^ 2) * Real.sqrt (∑ k, (ξ₁.g k - ξ₂.g k) ^ 2)) := by
  have h₁m := mem_feasibleCAlpha_iff.mp h₁
  have h₁C := feasibleCAlpha_subset_feasibleC a b α h₁
  have h₂C := feasibleCAlpha_subset_feasibleC a b α h₂
  have hR1_le : spectralNorm ξ₁.R ≤ 1 :=
    (spectralNorm_le_frobNorm ξ₁.R).trans
      (frobNorm_le_one_of_nonneg_sum_one (mem_feasibleC_iff.mp h₁C).2.1 (feasibleC_sum_R hb h₁C))
  have hP2_le : spectralNorm ξ₂.coupling ≤ 1 := by
    have hP2 := feasibleC_coupling_mem_couplings h₂C
    exact (spectralNorm_le_frobNorm _).trans
      (frobNorm_le_one_of_nonneg_sum_one (mem_couplings_iff.mp hP2).1
        (sum_couplings_eq_one ha hP2))
  have hD1_le : spectralNorm (Matrix.diagonal fun k ↦ (ξ₁.g k)⁻¹) ≤ α⁻¹ := by
    refine spectralNorm_diagonal_le (inv_nonneg.mpr hα.le) fun k ↦ ?_
    rw [abs_of_pos (inv_pos.mpr (hα.trans_le (h₁m.2 k)))]
    exact inv_anti₀ hα (h₁m.2 k)
  have hfactor :
      (gradGwObjF A B 0 ξ₁).Q - (gradGwObjF A B 0 ξ₂).Q =
        (-4 : ℝ) •
          (A * (ξ₁.coupling - ξ₂.coupling) * B * ξ₁.R * Matrix.diagonal (fun k ↦ (ξ₁.g k)⁻¹) +
           A * ξ₂.coupling * B *
             (ξ₁.R * Matrix.diagonal (fun k ↦ (ξ₁.g k)⁻¹) -
              ξ₂.R * Matrix.diagonal (fun k ↦ (ξ₂.g k)⁻¹))) := by
    simp only [gradGwObjF_Q, zero_smul, add_zero, ← smul_sub, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_assoc]
    congr 1
    abel
  rw [hfactor, frobNorm_smul, show |(-4 : ℝ)| = 4 by norm_num]
  have ht1 :
      frobNorm (A * (ξ₁.coupling - ξ₂.coupling) * B * ξ₁.R *
          Matrix.diagonal (fun k ↦ (ξ₁.g k)⁻¹)) ≤
        spectralNorm A * spectralNorm B * frobNorm (ξ₁.coupling - ξ₂.coupling) / α := by
    have hB0 := spectralNorm_nonneg B
    calc
      frobNorm (A * (ξ₁.coupling - ξ₂.coupling) * B * ξ₁.R *
          Matrix.diagonal (fun k ↦ (ξ₁.g k)⁻¹))
          ≤ frobNorm (A * (ξ₁.coupling - ξ₂.coupling) * B * ξ₁.R) *
              spectralNorm (Matrix.diagonal fun k ↦ (ξ₁.g k)⁻¹) :=
        frobNorm_mul_le_frobNorm_mul_spectralNorm _ _
      _ ≤ (frobNorm (A * (ξ₁.coupling - ξ₂.coupling) * B) * spectralNorm ξ₁.R) * α⁻¹ :=
        mul_le_mul (frobNorm_mul_le_frobNorm_mul_spectralNorm _ _) hD1_le
          (spectralNorm_nonneg _) (mul_nonneg (frobNorm_nonneg _) (spectralNorm_nonneg _))
      _ ≤ (frobNorm (A * (ξ₁.coupling - ξ₂.coupling)) * spectralNorm B * 1) * α⁻¹ := by
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hα.le)
        exact mul_le_mul (frobNorm_mul_le_frobNorm_mul_spectralNorm _ _) hR1_le
          (spectralNorm_nonneg _) (mul_nonneg (frobNorm_nonneg _) hB0)
      _ ≤ (spectralNorm A * frobNorm (ξ₁.coupling - ξ₂.coupling) * spectralNorm B * 1) * α⁻¹ := by
        refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hα.le)
        rw [mul_one, mul_one]
        exact mul_le_mul_of_nonneg_right (frobNorm_mul_le_spectralNorm_mul_frobNorm _ _) hB0
      _ = spectralNorm A * spectralNorm B * frobNorm (ξ₁.coupling - ξ₂.coupling) / α := by ring
  have ht2 :
      frobNorm (A * ξ₂.coupling * B *
          (ξ₁.R * Matrix.diagonal (fun k ↦ (ξ₁.g k)⁻¹) -
           ξ₂.R * Matrix.diagonal (fun k ↦ (ξ₂.g k)⁻¹))) ≤
        spectralNorm A * spectralNorm B *
          frobNorm (ξ₁.R * Matrix.diagonal (fun k ↦ (ξ₁.g k)⁻¹) -
            ξ₂.R * Matrix.diagonal (fun k ↦ (ξ₂.g k)⁻¹)) := by
    have hA0 := spectralNorm_nonneg A
    set D := ξ₁.R * Matrix.diagonal (fun k ↦ (ξ₁.g k)⁻¹) -
      ξ₂.R * Matrix.diagonal (fun k ↦ (ξ₂.g k)⁻¹)
    calc
      frobNorm (A * ξ₂.coupling * B * D)
          = frobNorm (A * (ξ₂.coupling * (B * D))) := by simp only [Matrix.mul_assoc]
      _ ≤ spectralNorm A * frobNorm (ξ₂.coupling * (B * D)) :=
        frobNorm_mul_le_spectralNorm_mul_frobNorm _ _
      _ ≤ spectralNorm A * (spectralNorm ξ₂.coupling * frobNorm (B * D)) :=
        mul_le_mul_of_nonneg_left (frobNorm_mul_le_spectralNorm_mul_frobNorm _ _) hA0
      _ ≤ spectralNorm A * (1 * (spectralNorm B * frobNorm D)) := by
        refine mul_le_mul_of_nonneg_left ?_ hA0
        exact mul_le_mul hP2_le (frobNorm_mul_le_spectralNorm_mul_frobNorm _ _)
          (frobNorm_nonneg _) zero_le_one
      _ = spectralNorm A * spectralNorm B * frobNorm D := by ring
  have hP := frobNorm_coupling_sub_le ha hb hα h₁ h₂
  have hR := frobNorm_R_diag_sub_le hb hα h₁ h₂
  have hM : 0 ≤ spectralNorm A * spectralNorm B :=
    mul_nonneg (spectralNorm_nonneg A) (spectralNorm_nonneg B)
  have hsum_le :
      frobNorm (A * (ξ₁.coupling - ξ₂.coupling) * B * ξ₁.R *
          Matrix.diagonal (fun k ↦ (ξ₁.g k)⁻¹) +
        A * ξ₂.coupling * B *
          (ξ₁.R * Matrix.diagonal (fun k ↦ (ξ₁.g k)⁻¹) -
           ξ₂.R * Matrix.diagonal (fun k ↦ (ξ₂.g k)⁻¹))) ≤
        spectralNorm A * spectralNorm B *
          (frobNorm (ξ₁.Q - ξ₂.Q) / α ^ 2 +
            (1 / α ^ 2 + 1 / α) * frobNorm (ξ₁.R - ξ₂.R) +
            (1 / α ^ 3 + 1 / α ^ 2) * Real.sqrt (∑ k, (ξ₁.g k - ξ₂.g k) ^ 2)) := by
    have htri := (frobNorm_add_le _ _).trans (add_le_add ht1 ht2)
    have hstep1 :
        spectralNorm A * spectralNorm B * frobNorm (ξ₁.coupling - ξ₂.coupling) / α ≤
          spectralNorm A * spectralNorm B *
            (frobNorm (ξ₁.Q - ξ₂.Q) / α + frobNorm (ξ₁.R - ξ₂.R) / α +
              Real.sqrt (∑ k, (ξ₁.g k - ξ₂.g k) ^ 2) / α ^ 2) / α :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hP hM) hα.le
    have hstep2 :
        spectralNorm A * spectralNorm B *
          frobNorm (ξ₁.R * Matrix.diagonal (fun k ↦ (ξ₁.g k)⁻¹) -
            ξ₂.R * Matrix.diagonal (fun k ↦ (ξ₂.g k)⁻¹)) ≤
          spectralNorm A * spectralNorm B *
            (frobNorm (ξ₁.R - ξ₂.R) / α + Real.sqrt (∑ k, (ξ₁.g k - ξ₂.g k) ^ 2) / α ^ 2) :=
      mul_le_mul_of_nonneg_left hR hM
    calc
      _ ≤ spectralNorm A * spectralNorm B *
            (frobNorm (ξ₁.Q - ξ₂.Q) / α + frobNorm (ξ₁.R - ξ₂.R) / α +
              Real.sqrt (∑ k, (ξ₁.g k - ξ₂.g k) ^ 2) / α ^ 2) / α +
          spectralNorm A * spectralNorm B *
            (frobNorm (ξ₁.R - ξ₂.R) / α + Real.sqrt (∑ k, (ξ₁.g k - ξ₂.g k) ^ 2) / α ^ 2) :=
        htri.trans (add_le_add hstep1 hstep2)
      _ = spectralNorm A * spectralNorm B *
            (frobNorm (ξ₁.Q - ξ₂.Q) / α ^ 2 +
              (1 / α ^ 2 + 1 / α) * frobNorm (ξ₁.R - ξ₂.R) +
              (1 / α ^ 3 + 1 / α ^ 2) * Real.sqrt (∑ k, (ξ₁.g k - ξ₂.g k) ^ 2)) := by
        field_simp [hα.ne']
        ring
  nlinarith [hsum_le]

/-- Component bound on `‖∇_R F_0(ξ₁) - ∇_R F_0(ξ₂)‖_F` by symmetry `(A, Q, a) ↔ (B, R, b)`. -/
private theorem frobNorm_gradR_zero_sub_le {a : n → ℝ} {b : m → ℝ} {α : ℝ}
    (ha : a ∈ Simplex n) (hb : b ∈ Simplex m) (hα : 0 < α)
    (A : Matrix n n ℝ) (B : Matrix m m ℝ)
    {ξ₁ ξ₂ : LowRankFactor n m r}
    (h₁ : ξ₁ ∈ feasibleCAlpha a b α) (h₂ : ξ₂ ∈ feasibleCAlpha a b α) :
    frobNorm ((gradGwObjF A B 0 ξ₁).R - (gradGwObjF A B 0 ξ₂).R) ≤
      4 * (spectralNorm A * spectralNorm B) *
        ((1 / α ^ 2 + 1 / α) * frobNorm (ξ₁.Q - ξ₂.Q) +
          frobNorm (ξ₁.R - ξ₂.R) / α ^ 2 +
          (1 / α ^ 3 + 1 / α ^ 2) * Real.sqrt (∑ k, (ξ₁.g k - ξ₂.g k) ^ 2)) := by
  let swap : LowRankFactor n m r → LowRankFactor m n r := fun ξ ↦ ⟨ξ.R, ξ.Q, ξ.g⟩
  have hswap_mem : ∀ {ξ : LowRankFactor n m r},
      ξ ∈ feasibleCAlpha a b α → swap ξ ∈ feasibleCAlpha b a α := by
    intro ξ hξ
    rw [mem_feasibleCAlpha_iff, mem_feasibleC_iff] at hξ ⊢
    rcases hξ with ⟨⟨hQ, hR, hg, hQr, hRr, hQc, hRc⟩, hαg⟩
    exact ⟨⟨hR, hQ, hg, hRr, hQr, hRc, hQc⟩, hαg⟩
  have hswap_cpl : ∀ ξ : LowRankFactor n m r, (swap ξ).coupling = ξ.couplingᵀ := by
    intro ξ
    simp only [swap, LowRankFactor.coupling_eq_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hswap_grad : ∀ ξ : LowRankFactor n m r,
      (gradGwObjF B A 0 (swap ξ)).Q = (gradGwObjF A B 0 ξ).R := by
    intro ξ
    simp only [gradGwObjF_Q, gradGwObjF_R, hswap_cpl, swap, zero_smul, add_zero]
  have h := frobNorm_gradQ_zero_sub_le hb ha hα B A (hswap_mem h₁) (hswap_mem h₂)
  rw [hswap_grad ξ₁, hswap_grad ξ₂, mul_comm (spectralNorm B) (spectralNorm A)] at h
  convert h using 1
  simp only [swap]
  ring

/-- Component bound on `‖∇_g F_0(ξ₁) - ∇_g F_0(ξ₂)‖₂` (corrected Appendix A.2, L1128–1130). -/
private theorem sqrt_sum_gradG_zero_sub_sq_le {a : n → ℝ} {b : m → ℝ} {α : ℝ}
    (ha : a ∈ Simplex n) (hb : b ∈ Simplex m) (hα : 0 < α)
    (A : Matrix n n ℝ) (B : Matrix m m ℝ)
    {ξ₁ ξ₂ : LowRankFactor n m r}
    (h₁ : ξ₁ ∈ feasibleCAlpha a b α) (h₂ : ξ₂ ∈ feasibleCAlpha a b α) :
    Real.sqrt (∑ k, ((gradGwObjF A B 0 ξ₁).g k - (gradGwObjF A B 0 ξ₂).g k) ^ 2) ≤
      4 * (spectralNorm A * spectralNorm B) *
        ((1 / α ^ 2 + 1 / α ^ 3) * frobNorm (ξ₁.Q - ξ₂.Q) +
          (1 / α ^ 2 + 1 / α ^ 3) * frobNorm (ξ₁.R - ξ₂.R) +
          (2 / α ^ 3 + 1 / α ^ 4) * Real.sqrt (∑ k, (ξ₁.g k - ξ₂.g k) ^ 2)) := by
  have h₁m := mem_feasibleCAlpha_iff.mp h₁
  have h₂m := mem_feasibleCAlpha_iff.mp h₂
  have h₁C := feasibleCAlpha_subset_feasibleC a b α h₁
  have h₂C := feasibleCAlpha_subset_feasibleC a b α h₂
  have hQ1T : spectralNorm ξ₁.Qᵀ ≤ 1 := by
    rw [spectralNorm_transpose]
    exact (spectralNorm_le_frobNorm _).trans
      (frobNorm_le_one_of_nonneg_sum_one (mem_feasibleC_iff.mp h₁C).1 (feasibleC_sum_Q ha h₁C))
  have hQ2T : spectralNorm ξ₂.Qᵀ ≤ 1 := by
    rw [spectralNorm_transpose]
    exact (spectralNorm_le_frobNorm _).trans
      (frobNorm_le_one_of_nonneg_sum_one (mem_feasibleC_iff.mp h₂C).1 (feasibleC_sum_Q ha h₂C))
  have hR1 : spectralNorm ξ₁.R ≤ 1 :=
    (spectralNorm_le_frobNorm _).trans
      (frobNorm_le_one_of_nonneg_sum_one (mem_feasibleC_iff.mp h₁C).2.1 (feasibleC_sum_R hb h₁C))
  have hP1F : frobNorm ξ₁.coupling ≤ 1 :=
    frobNorm_le_one_of_nonneg_sum_one
      (mem_couplings_iff.mp (feasibleC_coupling_mem_couplings h₁C)).1
      (sum_couplings_eq_one ha (feasibleC_coupling_mem_couplings h₁C))
  have hP1 : spectralNorm ξ₁.coupling ≤ 1 := (spectralNorm_le_frobNorm _).trans hP1F
  have hP2 : spectralNorm ξ₂.coupling ≤ 1 :=
    (spectralNorm_le_frobNorm _).trans
      (frobNorm_le_one_of_nonneg_sum_one
        (mem_couplings_iff.mp (feasibleC_coupling_mem_couplings h₂C)).1
        (sum_couplings_eq_one ha (feasibleC_coupling_mem_couplings h₂C)))
  set M₁ : Matrix r r ℝ := ξ₁.Qᵀ * A * ξ₁.coupling * B * ξ₁.R
  set M₂ : Matrix r r ℝ := ξ₂.Qᵀ * A * ξ₂.coupling * B * ξ₂.R
  have hA0 := spectralNorm_nonneg A
  have hB0 := spectralNorm_nonneg B
  have hAB0 : 0 ≤ spectralNorm A * spectralNorm B := mul_nonneg hA0 hB0
  have hM1F : frobNorm M₁ ≤ spectralNorm A * spectralNorm B := by
    calc
      frobNorm M₁ = frobNorm (ξ₁.Qᵀ * (A * (ξ₁.coupling * B * ξ₁.R))) := by
        simp only [M₁, Matrix.mul_assoc]
      _ ≤ spectralNorm ξ₁.Qᵀ * frobNorm (A * (ξ₁.coupling * B * ξ₁.R)) :=
        frobNorm_mul_le_spectralNorm_mul_frobNorm _ _
      _ ≤ 1 * (spectralNorm A * frobNorm (ξ₁.coupling * B * ξ₁.R)) :=
        mul_le_mul hQ1T (frobNorm_mul_le_spectralNorm_mul_frobNorm _ _)
          (frobNorm_nonneg _) zero_le_one
      _ ≤ 1 * (spectralNorm A * (frobNorm (ξ₁.coupling * B) * spectralNorm ξ₁.R)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hA0) zero_le_one
        exact frobNorm_mul_le_frobNorm_mul_spectralNorm _ _
      _ ≤ 1 * (spectralNorm A * ((frobNorm ξ₁.coupling * spectralNorm B) * 1)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hA0) zero_le_one
        exact mul_le_mul (frobNorm_mul_le_frobNorm_mul_spectralNorm _ _) hR1
          (spectralNorm_nonneg _) (mul_nonneg (frobNorm_nonneg _) hB0)
      _ ≤ 1 * (spectralNorm A * ((1 * spectralNorm B) * 1)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hA0) zero_le_one
        rw [mul_one, mul_one]
        exact mul_le_mul_of_nonneg_right hP1F hB0
      _ = spectralNorm A * spectralNorm B := by ring
  have hMdiff : frobNorm (M₁ - M₂) ≤
      spectralNorm A * spectralNorm B *
        (frobNorm (ξ₁.Q - ξ₂.Q) + frobNorm (ξ₁.coupling - ξ₂.coupling) +
          frobNorm (ξ₁.R - ξ₂.R)) := by
    have hsplit :
        M₁ - M₂ =
          (ξ₁.Q - ξ₂.Q)ᵀ * A * ξ₁.coupling * B * ξ₁.R +
          ξ₂.Qᵀ * A * (ξ₁.coupling - ξ₂.coupling) * B * ξ₁.R +
          ξ₂.Qᵀ * A * ξ₂.coupling * B * (ξ₁.R - ξ₂.R) := by
      simp only [M₁, M₂, Matrix.transpose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    rw [hsplit]
    have ha1 : frobNorm ((ξ₁.Q - ξ₂.Q)ᵀ * A * ξ₁.coupling * B * ξ₁.R) ≤
        spectralNorm A * spectralNorm B * frobNorm (ξ₁.Q - ξ₂.Q) := by
      calc
        frobNorm ((ξ₁.Q - ξ₂.Q)ᵀ * A * ξ₁.coupling * B * ξ₁.R)
            ≤ frobNorm ((ξ₁.Q - ξ₂.Q)ᵀ * A * ξ₁.coupling * B) * spectralNorm ξ₁.R :=
          frobNorm_mul_le_frobNorm_mul_spectralNorm _ _
        _ ≤ (frobNorm ((ξ₁.Q - ξ₂.Q)ᵀ * A * ξ₁.coupling) * spectralNorm B) * 1 :=
          mul_le_mul (frobNorm_mul_le_frobNorm_mul_spectralNorm _ _) hR1
            (spectralNorm_nonneg _) (mul_nonneg (frobNorm_nonneg _) hB0)
        _ ≤ ((frobNorm ((ξ₁.Q - ξ₂.Q)ᵀ * A) * spectralNorm ξ₁.coupling) * spectralNorm B) * 1 := by
          rw [mul_one, mul_one]
          exact mul_le_mul_of_nonneg_right (frobNorm_mul_le_frobNorm_mul_spectralNorm _ _) hB0
        _ ≤ (((frobNorm (ξ₁.Q - ξ₂.Q)ᵀ * spectralNorm A) * 1) * spectralNorm B) * 1 := by
          rw [mul_one, mul_one]
          refine mul_le_mul_of_nonneg_right ?_ hB0
          exact mul_le_mul (frobNorm_mul_le_frobNorm_mul_spectralNorm _ _) hP1
            (spectralNorm_nonneg _) (mul_nonneg (frobNorm_nonneg _) hA0)
        _ = spectralNorm A * spectralNorm B * frobNorm (ξ₁.Q - ξ₂.Q) := by
          rw [frobNorm_transpose]; ring
    have ha2 : frobNorm (ξ₂.Qᵀ * A * (ξ₁.coupling - ξ₂.coupling) * B * ξ₁.R) ≤
        spectralNorm A * spectralNorm B * frobNorm (ξ₁.coupling - ξ₂.coupling) := by
      calc
        frobNorm (ξ₂.Qᵀ * A * (ξ₁.coupling - ξ₂.coupling) * B * ξ₁.R)
            ≤ frobNorm (ξ₂.Qᵀ * A * (ξ₁.coupling - ξ₂.coupling) * B) * spectralNorm ξ₁.R :=
          frobNorm_mul_le_frobNorm_mul_spectralNorm _ _
        _ ≤ (frobNorm (ξ₂.Qᵀ * A * (ξ₁.coupling - ξ₂.coupling)) * spectralNorm B) * 1 :=
          mul_le_mul (frobNorm_mul_le_frobNorm_mul_spectralNorm _ _) hR1
            (spectralNorm_nonneg _) (mul_nonneg (frobNorm_nonneg _) hB0)
        _ = frobNorm (ξ₂.Qᵀ * (A * (ξ₁.coupling - ξ₂.coupling))) * spectralNorm B := by
          rw [mul_one, Matrix.mul_assoc]
        _ ≤ (spectralNorm ξ₂.Qᵀ * frobNorm (A * (ξ₁.coupling - ξ₂.coupling))) * spectralNorm B :=
          mul_le_mul_of_nonneg_right (frobNorm_mul_le_spectralNorm_mul_frobNorm _ _) hB0
        _ ≤ (1 * (spectralNorm A * frobNorm (ξ₁.coupling - ξ₂.coupling))) * spectralNorm B := by
          refine mul_le_mul_of_nonneg_right ?_ hB0
          exact mul_le_mul hQ2T (frobNorm_mul_le_spectralNorm_mul_frobNorm _ _)
            (frobNorm_nonneg _) zero_le_one
        _ = spectralNorm A * spectralNorm B * frobNorm (ξ₁.coupling - ξ₂.coupling) := by ring
    have ha3 : frobNorm (ξ₂.Qᵀ * A * ξ₂.coupling * B * (ξ₁.R - ξ₂.R)) ≤
        spectralNorm A * spectralNorm B * frobNorm (ξ₁.R - ξ₂.R) := by
      calc
        frobNorm (ξ₂.Qᵀ * A * ξ₂.coupling * B * (ξ₁.R - ξ₂.R))
            = frobNorm (ξ₂.Qᵀ * (A * (ξ₂.coupling * (B * (ξ₁.R - ξ₂.R))))) := by
          simp only [Matrix.mul_assoc]
        _ ≤ spectralNorm ξ₂.Qᵀ * frobNorm (A * (ξ₂.coupling * (B * (ξ₁.R - ξ₂.R)))) :=
          frobNorm_mul_le_spectralNorm_mul_frobNorm _ _
        _ ≤ 1 * (spectralNorm A * frobNorm (ξ₂.coupling * (B * (ξ₁.R - ξ₂.R)))) :=
          mul_le_mul hQ2T (frobNorm_mul_le_spectralNorm_mul_frobNorm _ _)
            (frobNorm_nonneg _) zero_le_one
        _ ≤ 1 * (spectralNorm A * (spectralNorm ξ₂.coupling * frobNorm (B * (ξ₁.R - ξ₂.R)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hA0) zero_le_one
          exact frobNorm_mul_le_spectralNorm_mul_frobNorm _ _
        _ ≤ 1 * (spectralNorm A * (1 * (spectralNorm B * frobNorm (ξ₁.R - ξ₂.R)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hA0) zero_le_one
          exact mul_le_mul hP2 (frobNorm_mul_le_spectralNorm_mul_frobNorm _ _)
            (frobNorm_nonneg _) zero_le_one
        _ = spectralNorm A * spectralNorm B * frobNorm (ξ₁.R - ξ₂.R) := by ring
    have htri :
        frobNorm ((ξ₁.Q - ξ₂.Q)ᵀ * A * ξ₁.coupling * B * ξ₁.R +
          ξ₂.Qᵀ * A * (ξ₁.coupling - ξ₂.coupling) * B * ξ₁.R +
          ξ₂.Qᵀ * A * ξ₂.coupling * B * (ξ₁.R - ξ₂.R)) ≤
        frobNorm ((ξ₁.Q - ξ₂.Q)ᵀ * A * ξ₁.coupling * B * ξ₁.R) +
          frobNorm (ξ₂.Qᵀ * A * (ξ₁.coupling - ξ₂.coupling) * B * ξ₁.R) +
          frobNorm (ξ₂.Qᵀ * A * ξ₂.coupling * B * (ξ₁.R - ξ₂.R)) :=
      (frobNorm_add_le _ _).trans (add_le_add (frobNorm_add_le _ _) le_rfl)
    linarith [htri, ha1, ha2, ha3]
  let v₁ : EuclideanSpace ℝ r := (EuclideanSpace.equiv r ℝ).symm fun k ↦
    ((ξ₁.g k)⁻¹ ^ 2 - (ξ₂.g k)⁻¹ ^ 2) * M₁ k k
  let v₂ : EuclideanSpace ℝ r := (EuclideanSpace.equiv r ℝ).symm fun k ↦
    (ξ₂.g k)⁻¹ ^ 2 * (M₁ k k - M₂ k k)
  have hvec_eq :
      Real.sqrt (∑ k, ((gradGwObjF A B 0 ξ₁).g k - (gradGwObjF A B 0 ξ₂).g k) ^ 2) =
        4 * ‖v₁ + v₂‖ := by
    have h4 :
        ∑ k, ((gradGwObjF A B 0 ξ₁).g k - (gradGwObjF A B 0 ξ₂).g k) ^ 2 =
          16 * ‖v₁ + v₂‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [gradGwObjF_g, zero_mul, add_zero, Real.norm_eq_abs, sq_abs]
      change (4 * M₁ k k / ξ₁.g k ^ 2 - 4 * M₂ k k / ξ₂.g k ^ 2) ^ 2 =
        16 * (((ξ₁.g k)⁻¹ ^ 2 - (ξ₂.g k)⁻¹ ^ 2) * M₁ k k +
          (ξ₂.g k)⁻¹ ^ 2 * (M₁ k k - M₂ k k)) ^ 2
      have hg1 : ξ₁.g k ≠ 0 := (hα.trans_le (h₁m.2 k)).ne'
      have hg2 : ξ₂.g k ≠ 0 := (hα.trans_le (h₂m.2 k)).ne'
      field_simp [hg1, hg2]
      ring
    rw [h4, Real.sqrt_mul (by norm_num), show (16 : ℝ) = 4 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num), Real.sqrt_sq (norm_nonneg _)]
  have hv1 : ‖v₁‖ ≤ 2 * (spectralNorm A * spectralNorm B) *
      Real.sqrt (∑ k, (ξ₁.g k - ξ₂.g k) ^ 2) / α ^ 3 := by
    have hM1diag : ∀ k, |M₁ k k| ≤ spectralNorm A * spectralNorm B := fun k ↦ by
      have h1 : |M₁ k k| ≤ Real.sqrt (∑ l, M₁ l l ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt
          (Finset.single_le_sum (fun l _ ↦ sq_nonneg (M₁ l l)) (Finset.mem_univ k))
      exact (h1.trans (sqrt_sum_diag_sq_le_frobNorm M₁)).trans hM1F
    have hsq : ‖v₁‖ ^ 2 ≤
        (spectralNorm A * spectralNorm B *
          Real.sqrt (∑ k : r, ((ξ₁.g k)⁻¹ ^ 2 - (ξ₂.g k)⁻¹ ^ 2) ^ 2)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, mul_pow,
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
      change (((ξ₁.g k)⁻¹ ^ 2 - (ξ₂.g k)⁻¹ ^ 2) * M₁ k k) ^ 2 ≤ _
      rw [mul_pow]
      have hmk : M₁ k k ^ 2 ≤ (spectralNorm A * spectralNorm B) ^ 2 := by
        rw [← sq_abs (M₁ k k)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hM1diag k) 2
      nlinarith [sq_nonneg ((ξ₁.g k)⁻¹ ^ 2 - (ξ₂.g k)⁻¹ ^ 2)]
    have hle1 : ‖v₁‖ ≤ spectralNorm A * spectralNorm B *
        Real.sqrt (∑ k : r, ((ξ₁.g k)⁻¹ ^ 2 - (ξ₂.g k)⁻¹ ^ 2) ^ 2) := by
      nlinarith [norm_nonneg v₁, mul_nonneg hAB0 (Real.sqrt_nonneg (∑ k : r,
        ((ξ₁.g k)⁻¹ ^ 2 - (ξ₂.g k)⁻¹ ^ 2) ^ 2))]
    calc
      ‖v₁‖ ≤ spectralNorm A * spectralNorm B *
          (2 * Real.sqrt (∑ k, (ξ₁.g k - ξ₂.g k) ^ 2) / α ^ 3) :=
        hle1.trans (mul_le_mul_of_nonneg_left (sqrt_sum_inv_sq_sub_inv_sq_le hα h₁m.2 h₂m.2) hAB0)
      _ = 2 * (spectralNorm A * spectralNorm B) *
          Real.sqrt (∑ k, (ξ₁.g k - ξ₂.g k) ^ 2) / α ^ 3 := by ring
  have hv2 : ‖v₂‖ ≤ frobNorm (M₁ - M₂) / α ^ 2 := by
    have hsq : ‖v₂‖ ^ 2 ≤ (frobNorm (M₁ - M₂) / α ^ 2) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, div_pow]
      have hle_diag : ∑ k, ‖v₂.ofLp k‖ ^ 2 ≤ (∑ k, (M₁ k k - M₂ k k) ^ 2) / α ^ 4 := by
        rw [Finset.sum_div]
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [Real.norm_eq_abs, sq_abs]
        change ((ξ₂.g k)⁻¹ ^ 2 * (M₁ k k - M₂ k k)) ^ 2 ≤ _
        rw [mul_pow]
        have hg2 : 0 < ξ₂.g k := hα.trans_le (h₂m.2 k)
        have h4 : ((ξ₂.g k)⁻¹ ^ 2) ^ 2 ≤ (α ^ 4)⁻¹ := by
          rw [show ((ξ₂.g k)⁻¹ ^ 2) ^ 2 = (ξ₂.g k ^ 4)⁻¹ by ring]
          refine inv_anti₀ (by positivity) ?_
          have h2 : α ^ 2 ≤ ξ₂.g k ^ 2 := by nlinarith [h₂m.2 k]
          nlinarith [h2, sq_nonneg α]
        calc
          ((ξ₂.g k)⁻¹ ^ 2) ^ 2 * (M₁ k k - M₂ k k) ^ 2
              ≤ (α ^ 4)⁻¹ * (M₁ k k - M₂ k k) ^ 2 :=
            mul_le_mul_of_nonneg_right h4 (sq_nonneg _)
          _ = (M₁ k k - M₂ k k) ^ 2 / α ^ 4 := by ring
      have hdiag_frob : ∑ k, (M₁ k k - M₂ k k) ^ 2 ≤ frobNorm (M₁ - M₂) ^ 2 := by
        have h := sqrt_sum_diag_sq_le_frobNorm (M₁ - M₂)
        have h2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h2
        simpa only [Matrix.sub_apply] using h2
      have hdiv := div_le_div_of_nonneg_right hdiag_frob (show 0 ≤ α ^ 4 by positivity)
      calc
        ∑ k, ‖v₂.ofLp k‖ ^ 2 ≤ frobNorm (M₁ - M₂) ^ 2 / α ^ 4 := hle_diag.trans hdiv
        _ = frobNorm (M₁ - M₂) ^ 2 / (α ^ 2) ^ 2 := by ring
    nlinarith [norm_nonneg v₂, div_nonneg (frobNorm_nonneg (M₁ - M₂)) (sq_nonneg α)]
  have hP := frobNorm_coupling_sub_le ha hb hα h₁ h₂
  rw [hvec_eq]
  have htri : ‖v₁ + v₂‖ ≤ ‖v₁‖ + ‖v₂‖ := norm_add_le v₁ v₂
  have hv2' : ‖v₂‖ ≤
      spectralNorm A * spectralNorm B *
        ((1 / α ^ 2 + 1 / α ^ 3) * frobNorm (ξ₁.Q - ξ₂.Q) +
          (1 / α ^ 2 + 1 / α ^ 3) * frobNorm (ξ₁.R - ξ₂.R) +
          1 / α ^ 4 * Real.sqrt (∑ k, (ξ₁.g k - ξ₂.g k) ^ 2)) := by
    have hstep : frobNorm (M₁ - M₂) / α ^ 2 ≤
        spectralNorm A * spectralNorm B *
          (frobNorm (ξ₁.Q - ξ₂.Q) +
            (frobNorm (ξ₁.Q - ξ₂.Q) / α + frobNorm (ξ₁.R - ξ₂.R) / α +
              Real.sqrt (∑ k, (ξ₁.g k - ξ₂.g k) ^ 2) / α ^ 2) +
            frobNorm (ξ₁.R - ξ₂.R)) / α ^ 2 := by
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg α)
      refine hMdiff.trans (mul_le_mul_of_nonneg_left ?_ hAB0)
      linarith
    calc
      ‖v₂‖ ≤ _ := hv2.trans hstep
      _ = _ := by field_simp [hα.ne']; ring
  calc
    4 * ‖v₁ + v₂‖ ≤ 4 * (‖v₁‖ + ‖v₂‖) := by linarith [htri]
    _ ≤ 4 * (2 * (spectralNorm A * spectralNorm B) *
          Real.sqrt (∑ k, (ξ₁.g k - ξ₂.g k) ^ 2) / α ^ 3 +
        spectralNorm A * spectralNorm B *
          ((1 / α ^ 2 + 1 / α ^ 3) * frobNorm (ξ₁.Q - ξ₂.Q) +
            (1 / α ^ 2 + 1 / α ^ 3) * frobNorm (ξ₁.R - ξ₂.R) +
            1 / α ^ 4 * Real.sqrt (∑ k, (ξ₁.g k - ξ₂.g k) ^ 2))) := by
      linarith [hv1, hv2']
    _ = 4 * (spectralNorm A * spectralNorm B) *
          ((1 / α ^ 2 + 1 / α ^ 3) * frobNorm (ξ₁.Q - ξ₂.Q) +
            (1 / α ^ 2 + 1 / α ^ 3) * frobNorm (ξ₁.R - ξ₂.R) +
            (2 / α ^ 3 + 1 / α ^ 4) * Real.sqrt (∑ k, (ξ₁.g k - ξ₂.g k) ^ 2)) := by
      ring

/-- **Euclidean Lipschitz continuity of `∇ F_0` on `𝒞(a, b, r, α)`**:
for `0 < α ≤ 1`, `‖∇ F_0(ξ₁) - ∇ F_0(ξ₂)‖ ≤ L_α ‖ξ₁ - ξ₂‖` (with sharp intermediate constant
`√560 ≤ 27`). -/
theorem norm_gradGwObjF_zero_sub_le {a : n → ℝ} {b : m → ℝ} {α : ℝ}
    (ha : a ∈ Simplex n) (hb : b ∈ Simplex m) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (A : Matrix n n ℝ) (B : Matrix m m ℝ)
    {ξ₁ ξ₂ : LowRankFactor n m r}
    (h₁ : ξ₁ ∈ feasibleCAlpha a b α) (h₂ : ξ₂ ∈ feasibleCAlpha a b α) :
    ‖gradGwObjF A B 0 ξ₁ - gradGwObjF A B 0 ξ₂‖ ≤ lAlpha A B α * ‖ξ₁ - ξ₂‖ := by
  set M : ℝ := spectralNorm A * spectralNorm B / α ^ 4
  set q : ℝ := frobNorm (ξ₁.Q - ξ₂.Q)
  set s : ℝ := frobNorm (ξ₁.R - ξ₂.R)
  set t : ℝ := Real.sqrt (∑ k, (ξ₁.g k - ξ₂.g k) ^ 2)
  have hM0 : 0 ≤ M := div_nonneg (mul_nonneg (spectralNorm_nonneg A) (spectralNorm_nonneg B))
    (by positivity)
  have hq0 : 0 ≤ q := frobNorm_nonneg _
  have hs0 : 0 ≤ s := frobNorm_nonneg _
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have hα_pow2 : α ^ 2 ≤ 1 := by nlinarith
  have hα_pow3 : α ^ 3 ≤ 1 := by nlinarith
  have hQ_bound : frobNorm ((gradGwObjF A B 0 ξ₁).Q - (gradGwObjF A B 0 ξ₂).Q) ≤
      M * (4 * q + 8 * s + 8 * t) := by
    have h := frobNorm_gradQ_zero_sub_le ha hb hα0 A B h₁ h₂
    have heq :
        4 * (spectralNorm A * spectralNorm B) *
          (q / α ^ 2 + (1 / α ^ 2 + 1 / α) * s + (1 / α ^ 3 + 1 / α ^ 2) * t) =
        M * (4 * α ^ 2 * q + 4 * (α ^ 2 + α ^ 3) * s + 4 * (α + α ^ 2) * t) := by
      dsimp only [M]; field_simp [hα0.ne']
    rw [heq] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hM0)
    nlinarith [hα0, hα1, hα_pow2, hα_pow3, hq0, hs0, ht0]
  have hR_bound : frobNorm ((gradGwObjF A B 0 ξ₁).R - (gradGwObjF A B 0 ξ₂).R) ≤
      M * (8 * q + 4 * s + 8 * t) := by
    have h := frobNorm_gradR_zero_sub_le ha hb hα0 A B h₁ h₂
    have heq :
        4 * (spectralNorm A * spectralNorm B) *
          ((1 / α ^ 2 + 1 / α) * q + s / α ^ 2 + (1 / α ^ 3 + 1 / α ^ 2) * t) =
        M * (4 * (α ^ 2 + α ^ 3) * q + 4 * α ^ 2 * s + 4 * (α + α ^ 2) * t) := by
      dsimp only [M]; field_simp [hα0.ne']
    rw [heq] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hM0)
    nlinarith [hα0, hα1, hα_pow2, hα_pow3, hq0, hs0, ht0]
  have hg_bound :
      Real.sqrt (∑ k, ((gradGwObjF A B 0 ξ₁).g k - (gradGwObjF A B 0 ξ₂).g k) ^ 2) ≤
        M * (8 * q + 8 * s + 12 * t) := by
    have h := sqrt_sum_gradG_zero_sub_sq_le ha hb hα0 A B h₁ h₂
    have heq :
        4 * (spectralNorm A * spectralNorm B) *
          ((1 / α ^ 2 + 1 / α ^ 3) * q + (1 / α ^ 2 + 1 / α ^ 3) * s +
            (2 / α ^ 3 + 1 / α ^ 4) * t) =
        M * (4 * (α ^ 2 + α) * q + 4 * (α ^ 2 + α) * s + 4 * (2 * α + 1) * t) := by
      dsimp only [M]; field_simp [hα0.ne']
    rw [heq] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hM0)
    nlinarith [hα0, hα1, hα_pow2, hq0, hs0, ht0]
  have hQsq : frobNorm ((gradGwObjF A B 0 ξ₁).Q - (gradGwObjF A B 0 ξ₂).Q) ^ 2 ≤
      M ^ 2 * (144 * (q ^ 2 + s ^ 2 + t ^ 2)) := by
    have h1 := pow_le_pow_left₀ (frobNorm_nonneg _) hQ_bound 2
    rw [mul_pow] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg M))
    nlinarith [sq_nonneg (8 * q - 4 * s), sq_nonneg (8 * q - 4 * t), sq_nonneg (8 * s - 8 * t)]
  have hRsq : frobNorm ((gradGwObjF A B 0 ξ₁).R - (gradGwObjF A B 0 ξ₂).R) ^ 2 ≤
      M ^ 2 * (144 * (q ^ 2 + s ^ 2 + t ^ 2)) := by
    have h1 := pow_le_pow_left₀ (frobNorm_nonneg _) hR_bound 2
    rw [mul_pow] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg M))
    nlinarith [sq_nonneg (4 * q - 8 * s), sq_nonneg (8 * q - 8 * t), sq_nonneg (8 * s - 4 * t)]
  have hgsq : (∑ k, ((gradGwObjF A B 0 ξ₁).g k - (gradGwObjF A B 0 ξ₂).g k) ^ 2) ≤
      M ^ 2 * (272 * (q ^ 2 + s ^ 2 + t ^ 2)) := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hg_bound 2
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _), mul_pow] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg M))
    nlinarith [sq_nonneg (8 * q - 8 * s), sq_nonneg (12 * q - 8 * t), sq_nonneg (12 * s - 8 * t)]
  have hnorm_diff : q ^ 2 + s ^ 2 + t ^ 2 = ‖ξ₁ - ξ₂‖ ^ 2 := by
    rw [LowRankFactor.norm_sq_eq_frob, LowRankFactor.sub_Q, LowRankFactor.sub_R,
      LowRankFactor.sub_g]
    dsimp only [q, s, t]
    rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    rfl
  have hsq : ‖gradGwObjF A B 0 ξ₁ - gradGwObjF A B 0 ξ₂‖ ^ 2 ≤ (lAlpha A B α * ‖ξ₁ - ξ₂‖) ^ 2 := by
    rw [LowRankFactor.norm_sq_eq_frob, LowRankFactor.sub_Q, LowRankFactor.sub_R,
      LowRankFactor.sub_g, lAlpha_eq, mul_pow]
    change frobNorm ((gradGwObjF A B 0 ξ₁).Q - (gradGwObjF A B 0 ξ₂).Q) ^ 2 +
        frobNorm ((gradGwObjF A B 0 ξ₁).R - (gradGwObjF A B 0 ξ₂).R) ^ 2 +
        (∑ k, ((gradGwObjF A B 0 ξ₁).g k - (gradGwObjF A B 0 ξ₂).g k) ^ 2) ≤
      (27 * M) ^ 2 * ‖ξ₁ - ξ₂‖ ^ 2
    rw [← hnorm_diff]
    have htot :
        M ^ 2 * (144 * (q ^ 2 + s ^ 2 + t ^ 2)) +
        M ^ 2 * (144 * (q ^ 2 + s ^ 2 + t ^ 2)) +
        M ^ 2 * (272 * (q ^ 2 + s ^ 2 + t ^ 2)) =
        560 * M ^ 2 * (q ^ 2 + s ^ 2 + t ^ 2) := by ring
    have h560 : 560 * M ^ 2 * (q ^ 2 + s ^ 2 + t ^ 2) ≤ (27 * M) ^ 2 * (q ^ 2 + s ^ 2 + t ^ 2) := by
      have hpos : 0 ≤ M ^ 2 * (q ^ 2 + s ^ 2 + t ^ 2) := by positivity
      nlinarith
    linarith [hQsq, hRsq, hgsq, htot, h560]
  have hrhs0 : 0 ≤ lAlpha A B α * ‖ξ₁ - ξ₂‖ := by
    rw [lAlpha_eq]
    exact mul_nonneg (by positivity) (norm_nonneg _)
  nlinarith [norm_nonneg (gradGwObjF A B 0 ξ₁ - gradGwObjF A B 0 ξ₂), hrhs0]

/-- **Proposition 4 (Appendix A.2, L1031–1036, repaired RHS `∇ H_neg`)**:
for `ε ≥ 0`, `0 < α ≤ 1 / |r|` (with `r` nonempty), and all `ξ₁, ξ₂ ∈ 𝒞₊(a, b, r, α)`,
`‖∇ F_ε(ξ₁) - ∇ F_ε(ξ₂)‖ ≤ L_{ε,α} ‖∇ H_neg(ξ₁) - ∇ H_neg(ξ₂)‖`. -/
theorem prop_grad_lipschitz_rel_entropy [Nonempty r] {a : n → ℝ} {b : m → ℝ} {ε α : ℝ}
    (ha : a ∈ Simplex n) (hb : b ∈ Simplex m)
    (hε : 0 ≤ ε) (hα0 : 0 < α) (hα_le : α ≤ 1 / (Fintype.card r : ℝ))
    (A : Matrix n n ℝ) (B : Matrix m m ℝ)
    {ξ₁ ξ₂ : LowRankFactor n m r}
    (h₁ : ξ₁ ∈ feasibleCAlphaPos a b α) (h₂ : ξ₂ ∈ feasibleCAlphaPos a b α) :
    ‖gradGwObjF A B ε ξ₁ - gradGwObjF A B ε ξ₂‖ ≤
      lEpsAlpha A B ε α * ‖gradNegEntropy ξ₁ - gradNegEntropy ξ₂‖ := by
  have hα1 : α ≤ 1 := by
    have hcard : (1 : ℝ) ≤ Fintype.card r := Nat.one_le_cast.mpr Fintype.card_pos
    exact hα_le.trans (div_le_one_of_le₀ hcard (by positivity))
  have hsplit :
      gradGwObjF A B ε ξ₁ - gradGwObjF A B ε ξ₂ =
        (gradGwObjF A B 0 ξ₁ - gradGwObjF A B 0 ξ₂) +
          ε • (gradNegEntropy ξ₁ - gradNegEntropy ξ₂) := by
    rw [gradGwObjF_eq_add_smul_gradNegEntropy A B ε ξ₁,
      gradGwObjF_eq_add_smul_gradNegEntropy A B ε ξ₂, smul_sub]
    abel
  have h0 := norm_gradGwObjF_zero_sub_le ha hb hα0 hα1 A B
    (feasibleCAlphaPos_subset_feasibleCAlpha a b α h₁)
    (feasibleCAlphaPos_subset_feasibleCAlpha a b α h₂)
  have hH := norm_sub_le_norm_gradNegEntropy_sub ha hb h₁ h₂
  have hL0 : 0 ≤ lAlpha A B α := by
    rw [lAlpha_eq]
    have := spectralNorm_nonneg A
    have := spectralNorm_nonneg B
    positivity
  calc
    ‖gradGwObjF A B ε ξ₁ - gradGwObjF A B ε ξ₂‖
        ≤ ‖gradGwObjF A B 0 ξ₁ - gradGwObjF A B 0 ξ₂‖ +
            ‖ε • (gradNegEntropy ξ₁ - gradNegEntropy ξ₂)‖ := by
          rw [hsplit]; exact norm_add_le _ _
    _ ≤ lAlpha A B α * ‖ξ₁ - ξ₂‖ + ε * ‖gradNegEntropy ξ₁ - gradNegEntropy ξ₂‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hε]
      exact add_le_add h0 le_rfl
    _ ≤ lAlpha A B α * ‖gradNegEntropy ξ₁ - gradNegEntropy ξ₂‖ +
          ε * ‖gradNegEntropy ξ₁ - gradNegEntropy ξ₂‖ :=
      add_le_add (mul_le_mul_of_nonneg_left hH hL0) le_rfl
    _ = (lAlpha A B α + ε) * ‖gradNegEntropy ξ₁ - gradNegEntropy ξ₂‖ := by ring
    _ ≤ lEpsAlpha A B ε α * ‖gradNegEntropy ξ₁ - gradNegEntropy ξ₂‖ := by
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [lAlpha_eq, lEpsAlpha_eq]
      linarith

end Proposition4

/-! ### Descent lemma and `L_{ε,α}`-relative smoothness of `F_ε` and `𝒬_{A,B} - ε H` -/

section RelativeSmoothnessTheorems

/-- **Euclidean descent lemma**: if `f` has `L`-Lipschitz gradient on a convex set `X`, then
`f y ≤ f x + ⟪gradf x, y - x⟫ + (L / 2) * ‖y - x‖²` for all `x, y ∈ X`. -/
theorem descent_lemma_of_hasGradientAt_lipschitz {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {X : Set E} (hX : Convex ℝ X) {f : E → ℝ} {gradf : E → E} {L : ℝ}
    (hgrad : ∀ z ∈ X, HasGradientAt f (gradf z) z)
    (hlip : ∀ u ∈ X, ∀ v ∈ X, ‖gradf u - gradf v‖ ≤ L * ‖u - v‖)
    {x y : E} (hx : x ∈ X) (hy : y ∈ X) :
    f y ≤ f x + ⟪gradf x, y - x⟫ + (L / 2) * ‖y - x‖ ^ 2 := by
  let path : ℝ → E := fun t ↦ x + t • (y - x)
  have hpath_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, path t ∈ X := by
    intro t ht
    have heq : path t = (1 - t) • x + t • y := by
      dsimp only [path]
      rw [smul_sub, sub_smul, one_smul]
      abel
    rw [heq]
    exact hX hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  let φ : ℝ → ℝ := fun t ↦
    f (path t) - f x - t * ⟪gradf x, y - x⟫ - (L / 2) * t ^ 2 * ‖y - x‖ ^ 2
  have hφ0 : φ 0 = 0 := by simp [φ, path]
  have hφ1 : φ 1 = f y - f x - ⟪gradf x, y - x⟫ - (L / 2) * ‖y - x‖ ^ 2 := by
    simp [φ, path]
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt φ (⟪gradf (path t) - gradf x, y - x⟫ - L * t * ‖y - x‖ ^ 2) t := by
    intro t ht
    have hpath_d : HasDerivAt path (y - x) t := by
      have := (hasDerivAt_id' t).smul_const (y - x)
      simpa only [one_smul] using this.const_add x
    have hf_d : HasDerivAt (fun s ↦ f (path s)) ⟪gradf (path t), y - x⟫ t := by
      have hfd := (hasGradientAt_iff_hasFDerivAt.mp
        (hgrad (path t) (hpath_mem t ht))).comp_hasDerivAt t hpath_d
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hfd
    have hlin_d : HasDerivAt (fun s : ℝ ↦ s * ⟪gradf x, y - x⟫) ⟪gradf x, y - x⟫ t := by
      simpa only [one_mul] using (hasDerivAt_id' t).mul_const ⟪gradf x, y - x⟫
    have hquad_d : HasDerivAt (fun s : ℝ ↦ (L / 2) * s ^ 2 * ‖y - x‖ ^ 2)
        (L * t * ‖y - x‖ ^ 2) t := by
      have h1 := (((hasDerivAt_id' t).pow 2).const_mul (L / 2)).mul_const (‖y - x‖ ^ 2)
      convert h1 using 1
      ring
    convert ((hf_d.sub_const (f x)).sub hlin_d).sub hquad_d using 1
    rw [inner_sub_left]
  have hanti : AntitoneOn φ (Set.Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun t ↦ ⟪gradf (path t) - gradf x, y - x⟫ - L * t * ‖y - x‖ ^ 2)
      (convex_Icc 0 1)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt) ?_ ?_
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t ⟨ht.1.le, ht.2.le⟩).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have hcs : ⟪gradf (path t) - gradf x, y - x⟫ ≤ ‖gradf (path t) - gradf x‖ * ‖y - x‖ :=
        real_inner_le_norm _ _
      have hl := hlip (path t) (hpath_mem t ⟨ht.1.le, ht.2.le⟩) x hx
      have hdist : ‖path t - x‖ = t * ‖y - x‖ := by
        simp only [path, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
      rw [hdist] at hl
      have hmul := mul_le_mul_of_nonneg_right hl (norm_nonneg (y - x))
      nlinarith [hcs, hmul]
  have hle := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  rw [hφ0, hφ1] at hle
  linarith

variable {n m r : Type u} [Fintype n] [Fintype m] [Fintype r]
  [DecidableEq n] [DecidableEq m] [DecidableEq r]

/-- **Relative smoothness of `F_ε` w.r.t. `H_neg` on `𝒞₊(a, b, r, α)`** (Appendix A.2):
for symmetric `A, B`, `ε ≥ 0`, `0 < α ≤ 1 / |r|`, `F_ε` is `L_{ε,α}`-smooth relatively to
`H_neg` for any `ξ₁ ∈ 𝒞₊(a, b, r, α)` and `ξ₂ ∈ 𝒞(a, b, r, α)`. -/
theorem gwObjF_relSmooth_step [Nonempty r] {a : n → ℝ} {b : m → ℝ} {ε α : ℝ}
    (ha : a ∈ Simplex n) (hb : b ∈ Simplex m)
    (hε : 0 ≤ ε) (hα0 : 0 < α) (hα_le : α ≤ 1 / (Fintype.card r : ℝ))
    {A : Matrix n n ℝ} {B : Matrix m m ℝ} (hA : A.IsSymm) (hB : B.IsSymm)
    {ξ₁ ξ₂ : LowRankFactor n m r}
    (h₁ : ξ₁ ∈ feasibleCAlphaPos a b α) (h₂ : ξ₂ ∈ feasibleCAlpha a b α) :
    gwObjF A B ε ξ₂ ≤
      gwObjF A B ε ξ₁ + ⟪gradGwObjF A B ε ξ₁, ξ₂ - ξ₁⟫ + lEpsAlpha A B ε α * klDiv ξ₂ ξ₁ := by
  have hα1 : α ≤ 1 := by
    have hcard : (1 : ℝ) ≤ Fintype.card r := Nat.one_le_cast.mpr Fintype.card_pos
    exact hα_le.trans (div_le_one_of_le₀ hcard (by positivity))
  have h₁p := mem_feasibleCAlphaPos_iff.mp h₁
  have hdesc0 :
      gwObjF A B 0 ξ₂ ≤
        gwObjF A B 0 ξ₁ + ⟪gradGwObjF A B 0 ξ₁, ξ₂ - ξ₁⟫ +
          (lAlpha A B α / 2) * ‖ξ₂ - ξ₁‖ ^ 2 := by
    refine descent_lemma_of_hasGradientAt_lipschitz (feasibleCAlpha_convex a b α)
      (fun z hz ↦ hasGradientAt_gwObjF_zero hA hB
        (fun k ↦ ((mem_feasibleC_iff.mp (feasibleCAlpha_subset_feasibleC a b α hz)).2.2.1 k).ne'))
      (fun u hu v hv ↦ norm_gradGwObjF_zero_sub_le ha hb hα0 hα1 A B hu hv) h₁p.1 h₂
  have hkl_lb : ‖ξ₂ - ξ₁‖ ^ 2 / 2 ≤ klDiv ξ₂ ξ₁ :=
    half_norm_sq_le_klDiv ha hb (feasibleCAlpha_subset_feasibleC a b α h₂) h₁
  have hL0 : 0 ≤ lAlpha A B α := by
    rw [lAlpha_eq]
    have := spectralNorm_nonneg A
    have := spectralNorm_nonneg B
    positivity
  have hF0_rel :
      gwObjF A B 0 ξ₂ ≤
        gwObjF A B 0 ξ₁ + ⟪gradGwObjF A B 0 ξ₁, ξ₂ - ξ₁⟫ + lAlpha A B α * klDiv ξ₂ ξ₁ := by
    have hmul : (lAlpha A B α / 2) * ‖ξ₂ - ξ₁‖ ^ 2 ≤ lAlpha A B α * klDiv ξ₂ ξ₁ := by
      calc
        (lAlpha A B α / 2) * ‖ξ₂ - ξ₁‖ ^ 2 = lAlpha A B α * (‖ξ₂ - ξ₁‖ ^ 2 / 2) := by ring
        _ ≤ lAlpha A B α * klDiv ξ₂ ξ₁ := mul_le_mul_of_nonneg_left hkl_lb hL0
    linarith
  have hkl_def :
      negEntropy ξ₂ = negEntropy ξ₁ + ⟪gradNegEntropy ξ₁, ξ₂ - ξ₁⟫ + klDiv ξ₂ ξ₁ := by
    rw [klDiv_eq_bregmanDiv, bregmanDiv]
    ring
  have hkl_nonneg : 0 ≤ klDiv ξ₂ ξ₁ := by
    have h₁C := mem_feasibleC_iff.mp (feasibleCAlpha_subset_feasibleC a b α h₁p.1)
    have h₂C := mem_feasibleC_iff.mp (feasibleCAlpha_subset_feasibleC a b α h₂)
    exact klDiv_nonneg h₂C.1 h₂C.2.1 (fun k ↦ (h₂C.2.2.1 k).le) h₁p.2.1 h₁p.2.2 h₁C.2.2.1
  have hL_le : lAlpha A B α + ε ≤ lEpsAlpha A B ε α := by
    rw [lAlpha_eq, lEpsAlpha_eq]
    linarith
  rw [gwObjF_eq, gwObjF_eq, gradGwObjF_eq_add_smul_gradNegEntropy, inner_add_left,
    real_inner_smul_left]
  rw [gwObjF_eq, gwObjF_eq, zero_mul, add_zero, zero_mul, add_zero] at hF0_rel
  have hε_eq :
      ε * negEntropy ξ₂ =
        ε * negEntropy ξ₁ + ε * ⟪gradNegEntropy ξ₁, ξ₂ - ξ₁⟫ + ε * klDiv ξ₂ ξ₁ := by
    rw [hkl_def]; ring
  nlinarith [hF0_rel, hε_eq, mul_le_mul_of_nonneg_right hL_le hkl_nonneg]

/-- `F_ε` is `L_{ε,α}`-smooth relatively to `H_neg` on `𝒞₊(a, b, r, α)` (Appendix A.2). -/
theorem gwObjF_isRelativelySmooth [Nonempty r] {a : n → ℝ} {b : m → ℝ} {ε α : ℝ}
    (ha : a ∈ Simplex n) (hb : b ∈ Simplex m)
    (hε : 0 ≤ ε) (hα0 : 0 < α) (hα_le : α ≤ 1 / (Fintype.card r : ℝ))
    {A : Matrix n n ℝ} {B : Matrix m m ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    IsRelativelySmooth (feasibleCAlphaPos (r := r) a b α)
      negEntropy gradNegEntropy (gwObjF A B ε) (gradGwObjF A B ε) (lEpsAlpha A B ε α) := by
  rw [isRelativelySmooth_iff]
  intro ξ₁ h₁ ξ₂ h₂
  simpa only [← klDiv_eq_bregmanDiv] using
    gwObjF_relSmooth_step ha hb hε hα0 hα_le hA hB h₁
      (feasibleCAlphaPos_subset_feasibleCAlpha a b α h₂)

/-- The full doubly regularized low-rank GW objective `𝒬_{A,B}(P) - ε H(Q, R, g)` is
`L_{ε,α}`-smooth relatively to `H_neg` on `𝒞₊(a, b, r, α)`. -/
theorem gwFullObj_isRelativelySmooth [Nonempty r] {a : n → ℝ} {b : m → ℝ} {ε α : ℝ}
    (ha : a ∈ Simplex n) (hb : b ∈ Simplex m)
    (hε : 0 ≤ ε) (hα0 : 0 < α) (hα_le : α ≤ 1 / (Fintype.card r : ℝ))
    {A : Matrix n n ℝ} {B : Matrix m m ℝ} (hA : A.IsSymm) (hB : B.IsSymm) :
    IsRelativelySmooth (feasibleCAlphaPos (r := r) a b α)
      negEntropy gradNegEntropy (gwFullObj A B ε) (gradGwObjF A B ε) (lEpsAlpha A B ε α) := by
  rw [isRelativelySmooth_iff]
  intro ξ₁ h₁ ξ₂ h₂
  have h₁a := feasibleCAlphaPos_subset_feasibleCAlpha a b α h₁
  have h₂a := feasibleCAlphaPos_subset_feasibleCAlpha a b α h₂
  have hstep := gwObjF_relSmooth_step ha hb hε hα0 hα_le hA hB h₁ h₂a
  rw [gwFullObj_eq_const_add_gwObjF A hB ε (feasibleCAlpha_subset_feasibleC a b α h₁a),
    gwFullObj_eq_const_add_gwObjF A hB ε (feasibleCAlpha_subset_feasibleC a b α h₂a),
    ← klDiv_eq_bregmanDiv]
  linarith

end RelativeSmoothnessTheorems

end Papers.arxiv_2106_01128

end
