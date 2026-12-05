module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew David Pearce, Armin Hatefi,
   "Multiple Observers Ranked Set Samples for Shrinkage Estimators", arXiv:2110.07851 (v1),
   https://arxiv.org/abs/2110.07851. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.GeneralizedLinear.BinaryChoice
public import PaperLib.Statistics.Dependence.Correlation
public import PaperLib.Statistics.LinearModel.MultipleOLS
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2110_07851.LogisticShrinkage

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Probability.Independence.Basic

/-!
# Source Notes and Counterexamples for `arXiv:2110.07851v1`

This module formalizes concrete, standard-Lean-axiom counterexamples refuting six literal
statements and formulas in Pearce and Hatefi (*Multiple Observers Ranked Set Samples for Shrinkage
Estimators*, `arXiv:2110.07851v1`, `shrinkage_oct5.tex`), together with the general correlation
formula for the swapped Dell--Clutter expression and the repaired Dell--Clutter observer generator.

## Main declarations

* `errata_lemma_rao_literal_false`, `errata_lemma_rao_missing_inv_false`,
  `errata_lemma_rao_singular_sum_counterexample`: refutations of the literal Rao/Woodbury matrix
  inversion formula and singular-sum counterexample.
* `errata_canonical_design_transpose_false`: refutation of the transposed canonical design matrix
  `Z = Xᵀ * U` under full standing orthogonal diagonalization hypotheses.
* `paperLiteralLogisticLogLik`, `errata_logistic_loglik_literal_strictMono`,
  `errata_logistic_loglik_literal_no_max`: strict monotonicity and nonexistence of a global
  maximizer for the misprinted logistic log-likelihood.
* `errata_logistic_irls_argmax_not_exists`: nonexistence of a global maximizer for the IRLS
  weighted least-squares objective with actual binary response `y = ![1, 0]`.
* `paperLiteralLogisticLiuMSE`, `errata_logistic_liu_mse_literal_ne`: trace and full MSE
  mismatch for the misprinted Liu-type logistic MSE formula.
* `errata_dell_clutter_corr_false`, `pearsonCorr_dellClutter_literal`, `dellClutterRepaired`,
  `variance_dellClutterRepaired`, `variance_dellClutterRepaired_eq_one`,
  `pearsonCorr_dellClutterRepaired`: refutation and general correlation formula
  `√(1 - ρ ^ 2)` for the swapped-coefficient observer generator, and proof of variance preservation
  and target correlation `ρ` for the corrected generator.

## Source correspondence

* `arXiv:2110.07851v1` (`shrinkage_oct5.tex`): `` (lines 555--560),
  `` (lines 251--260), `\eqref{ll-logistic}` (lines 420--423), `\eqref{hosmer_rss}`
  (lines 676--689), `\eqref{mse_rss}` (lines 713--727), and Section 5 Dell--Clutter formula
  (line 826).

## Formalization notes

See `Papers/arxiv_2110_07851/README.md` (`## Formalization Notes`) for collegial notes on these
six repairable source discrepancies; each disproof and theorem in this module is proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2110_07851

open MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory
open scoped Matrix ProbabilityTheory

private lemma smul_one_inv {n : Type*} [Fintype n] [DecidableEq n] {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix n n ℝ))⁻¹ = c⁻¹ • (1 : Matrix n n ℝ) :=
  Matrix.inv_eq_right_inv (by simp [smul_smul, hc])

private lemma fin_one_one_add_one :
    (1 : Matrix (Fin 1) (Fin 1) ℝ) + 1 = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; fin_cases i; fin_cases j; simp; norm_num

private lemma logisticWeight_zero : logisticWeight (0 : ℝ) = 1 / 4 := by
  rw [logisticWeight_def, Real.sigmoid_zero]; norm_num

/-! ### 1. Rao / Woodbury Matrix Inversion Formula -/

section RaoLemmaErrata

/-- Refutation of the literal Rao/Woodbury formula where the second factor inside the middle
parenthesis is `C` instead of `D` and the inverse on the capacitance matrix is omitted. Even when
`A`, `C`, `A + B * C * D`, and `C⁻¹ + D * A⁻¹ * B` are all positive definite,
`(A + B * C * D)⁻¹ ≠ A⁻¹ - A⁻¹ * B * (C⁻¹ + C * A⁻¹ * B) * D * A⁻¹` for `A = B = C = D = 1`
(`1 / 2 ≠ -1`). -/
theorem errata_lemma_rao_literal_false :
    ∃ A B C D : Matrix (Fin 1) (Fin 1) ℝ,
      A.PosDef ∧ C.PosDef ∧ (A + B * C * D).PosDef ∧ (C⁻¹ + D * A⁻¹ * B).PosDef ∧
        (A + B * C * D)⁻¹ ≠ A⁻¹ - A⁻¹ * B * (C⁻¹ + C * A⁻¹ * B) * D * A⁻¹ := by
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have h2pd : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := h1.smul (by norm_num)
  refine ⟨1, 1, 1, 1, h1, h1, ?_, ?_, ?_⟩
  · simpa only [Matrix.mul_one, fin_one_one_add_one] using h2pd
  · simpa only [inv_one, Matrix.mul_one, fin_one_one_add_one] using h2pd
  · intro heq
    have h00 := congrFun₂ heq 0 0
    simp only [inv_one, Matrix.one_mul, fin_one_one_add_one,
      smul_one_inv (c := 2) (by norm_num), Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    norm_num at h00

/-- Refutation showing that omitting the matrix inverse on the middle capacitance factor in the
Woodbury identity still fails even after correcting `C` to `D` inside `C⁻¹ + D * A⁻¹ * B`, on
positive-definite `1 × 1` matrices `A = B = C = D = 1` (`1 / 2 ≠ -1`). -/
theorem errata_lemma_rao_missing_inv_false :
    ∃ A B C D : Matrix (Fin 1) (Fin 1) ℝ,
      A.PosDef ∧ C.PosDef ∧ (A + B * C * D).PosDef ∧ (C⁻¹ + D * A⁻¹ * B).PosDef ∧
        (A + B * C * D)⁻¹ ≠ A⁻¹ - A⁻¹ * B * (C⁻¹ + D * A⁻¹ * B) * D * A⁻¹ := by
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  have h2pd : ((2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosDef := h1.smul (by norm_num)
  refine ⟨1, 1, 1, 1, h1, h1, ?_, ?_, ?_⟩
  · simpa only [Matrix.mul_one, fin_one_one_add_one] using h2pd
  · simpa only [inv_one, Matrix.mul_one, fin_one_one_add_one] using h2pd
  · intro heq
    have h00 := congrFun₂ heq 0 0
    simp only [inv_one, Matrix.one_mul, fin_one_one_add_one,
      smul_one_inv (c := 2) (by norm_num), Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one] at h00
    norm_num at h00

/-- Even when `A` and `C` are positive definite (hence nonsingular), `A + B * C * D` and the
capacitance matrix `C⁻¹ + D * A⁻¹ * B` need not be invertible: for `A = 1, B = 1, C = 1, D = -1`,
both vanish (`0`). -/
theorem errata_lemma_rao_singular_sum_counterexample :
    ∃ A B C D : Matrix (Fin 1) (Fin 1) ℝ,
      A.PosDef ∧ C.PosDef ∧
        A + B * C * D = 0 ∧ ¬ IsUnit (A + B * C * D) ∧
        C⁻¹ + D * A⁻¹ * B = 0 ∧ ¬ IsUnit (C⁻¹ + D * A⁻¹ * B) := by
  have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  refine ⟨1, 1, 1, -1, h1, h1, ?_, ?_, ?_, ?_⟩ <;> simp

end RaoLemmaErrata

/-! ### 2. Canonical Design Matrix -/

section CanonicalDesignErrata

/-- Refutation of the transposed canonical design matrix `Z = Xᵀ * U` under every standing
hypothesis of `shrinkage_oct5.tex:251--260`: for `X = Matrix.of ![![0, -1], ![2, 0]]`, `U = 1`,
and `β = ![0, 1]`, `X` has full column rank and `U` orthogonally diagonalizes `S = Xᵀ * X` into
`diag(4, 1)`, yet `(Xᵀ * U) *ᵥ (Uᵀ *ᵥ β) = ![2, 0] ≠ ![-1, 0] = X *ᵥ β` and
`(Xᵀ * U)ᵀ * (Xᵀ * U) = diag(1, 4) ≠ diag(4, 1)` (whereas `Z = X * U` preserves both). -/
theorem errata_canonical_design_transpose_false :
    ∃ (X U : Matrix (Fin 2) (Fin 2) ℝ) (β : Fin 2 → ℝ),
      Function.Injective X.mulVec ∧ Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
        Uᵀ * (Xᵀ * X) * U = Matrix.diagonal ![4, 1] ∧
        (Xᵀ * U) *ᵥ (Uᵀ *ᵥ β) ≠ X *ᵥ β ∧
        (Xᵀ * U)ᵀ * (Xᵀ * U) ≠ Matrix.diagonal ![4, 1] := by
  let X : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, -1], ![2, 0]]
  let U : Matrix (Fin 2) (Fin 2) ℝ := 1
  let β : Fin 2 → ℝ := ![0, 1]
  have hX : Function.Injective X.mulVec := by
    intro u v huv
    have h0 := congrFun huv 0
    have h1 := congrFun huv 1
    simp only [X, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h0 h1
    ext i
    fin_cases i <;> dsimp <;> linarith
  have hdiag : Uᵀ * (Xᵀ * X) * U = Matrix.diagonal ![4, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [X, U, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  refine ⟨X, U, β, hX, by simp [U], by simp [U], hdiag, ?_, ?_⟩
  · intro heq
    have h0 := congrFun heq 0
    simp only [X, U, β, Matrix.mul_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue] at h0
    norm_num at h0
  · intro heq
    have h00 := congrFun₂ heq 0 0
    simp only [X, U, Matrix.mul_one, Matrix.transpose_transpose, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
      Matrix.diagonal_apply_eq] at h00
    norm_num at h00

end CanonicalDesignErrata

/-! ### 3. Logistic Log-Likelihood -/

section LogisticLogLikErrata

/-- Misprinted logistic log-likelihood expression
`∑ i, (-Real.log (1 + Real.exp (-(X *ᵥ β) i)) + y i * (X *ᵥ β) i)`, missing the `-1` shift on
`y i` relative to the true Bernoulli logistic log-likelihood `logisticLogLik`. -/
noncomputable def paperLiteralLogisticLogLik {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) : ℝ :=
  ∑ i : ι, (-Real.log (1 + Real.exp (-(X *ᵥ β) i)) + y i * (X *ᵥ β) i)

/-- Definitional expansion of `paperLiteralLogisticLogLik`. -/
theorem paperLiteralLogisticLogLik_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) :
    paperLiteralLogisticLogLik X y β =
      ∑ i : ι, (-Real.log (1 + Real.exp (-(X *ᵥ β) i)) + y i * (X *ᵥ β) i) := by rfl

private lemma fin_two_one_col_injective :
    Function.Injective (Matrix.of ![![1], ![(1 : ℝ)]] : Matrix (Fin 2) (Fin 1) ℝ).mulVec := by
  intro u v huv
  have h0 := congrFun huv 0
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
    Matrix.cons_val_zero, Fin.isValue, one_mul] at h0
  ext i
  fin_cases i
  exact h0

private lemma paperLiteralLogisticLogLik_fin2_eval (t : ℝ) :
    paperLiteralLogisticLogLik (Matrix.of ![![1], ![(1 : ℝ)]]) (![1, 0]) (fun _ ↦ t) =
      t - 2 * Real.log (1 + Real.exp (-t)) := by
  rw [paperLiteralLogisticLogLik_def, Fin.sum_univ_two]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, one_mul, zero_mul, add_zero]
  ring

/-- On the full-rank non-separable binary dataset `X = Matrix.of ![![1], ![1]]`, `y = ![1, 0]`,
the literal log-likelihood `paperLiteralLogisticLogLik` is strictly increasing in the scalar
coefficient `t` everywhere on `ℝ` (with derivative `1 + 2 * Real.exp (-t) / (1 + Real.exp (-t))`).
-/
theorem errata_logistic_loglik_literal_strictMono :
    let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
    let y : Fin 2 → ℝ := ![1, 0]
    Function.Injective X.mulVec ∧ (∀ i : Fin 2, y i = 0 ∨ y i = 1) ∧
      StrictMono (fun t : ℝ ↦ paperLiteralLogisticLogLik X y (fun _ ↦ t)) := by
  intro X y
  refine ⟨fin_two_one_col_injective, fun i ↦ by fin_cases i <;> simp [y], ?_⟩
  have hfun : (fun t : ℝ ↦ paperLiteralLogisticLogLik X y (fun _ ↦ t)) =
      fun t : ℝ ↦ t - 2 * Real.log (1 + Real.exp (-t)) :=
    funext paperLiteralLogisticLogLik_fin2_eval
  rw [hfun]
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ s - 2 * Real.log (1 + Real.exp (-s)))
      (1 + 2 * (Real.exp (-t) / (1 + Real.exp (-t)))) t := by
    intro t
    have hexp : HasDerivAt (fun s : ℝ ↦ 1 + Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id' t).neg.exp.const_add 1
    have hlog := hexp.log (by positivity : 1 + Real.exp (-t) ≠ 0)
    have hsub := (hasDerivAt_id' t).fun_sub (hlog.const_mul 2)
    simpa [mul_neg, neg_div, sub_neg_eq_add] using hsub
  refine strictMono_of_deriv_pos fun t ↦ ?_
  rw [(hderiv t).deriv]
  positivity

/-- On the same full-rank non-separable binary dataset `X = Matrix.of ![![1], ![1]]`, `y = ![1, 0]`,
the true log-likelihood `logisticLogLik X y` attains its unique global maximum at `β = 0`, whereas
`paperLiteralLogisticLogLik X y` has no global maximizer on `Fin 1 → ℝ`. -/
theorem errata_logistic_loglik_literal_no_max :
    let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
    let y : Fin 2 → ℝ := ![1, 0]
    Function.Injective X.mulVec ∧ (∀ i : Fin 2, y i = 0 ∨ y i = 1) ∧
      IsMaxOn (logisticLogLik X y) Set.univ (0 : Fin 1 → ℝ) ∧
      (∀ β : Fin 1 → ℝ, IsMaxOn (logisticLogLik X y) Set.univ β → β = 0) ∧
      ¬ ∃ β₀ : Fin 1 → ℝ, IsMaxOn (paperLiteralLogisticLogLik X y) Set.univ β₀ := by
  intro X y
  have hloglik (β : Fin 1 → ℝ) :
      logisticLogLik X y β = -2 * bernoulliNLL (1 / 2) (β 0) := by
    rw [logisticLogLik_def, Fin.sum_univ_two, bernoulliNLL_eq_neg_mul_add_log_one_add_exp]
    simp only [X, y, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, one_mul, zero_mul, zero_sub]
    ring
  have hmax0 : IsMaxOn (logisticLogLik X y) Set.univ (0 : Fin 1 → ℝ) := by
    intro β _
    change logisticLogLik X y β ≤ logisticLogLik X y 0
    rw [hloglik β, hloglik 0, Pi.zero_apply]
    have hmin := isMinOn_bernoulliNLL_half_zero (Set.mem_univ (β 0))
    change bernoulliNLL (1 / 2) 0 ≤ bernoulliNLL (1 / 2) (β 0) at hmin
    linarith
  have huniq : ∀ β : Fin 1 → ℝ, IsMaxOn (logisticLogLik X y) Set.univ β → β = 0 := by
    intro β hmax
    have hmin : IsMinOn (bernoulliNLL (1 / 2)) Set.univ (β 0) := by
      intro t _
      have hle := hmax (Set.mem_univ (fun _ : Fin 1 ↦ t))
      change logisticLogLik X y (fun _ ↦ t) ≤ logisticLogLik X y β at hle
      rw [hloglik (fun _ ↦ t), hloglik β] at hle
      change bernoulliNLL (1 / 2) (β 0) ≤ bernoulliNLL (1 / 2) t
      linarith
    have h0 := (isMinOn_bernoulliNLL_iff (by norm_num) (β 0)).mp hmin
    rw [show (1 / 2 : ℝ) / (1 - 1 / 2) = 1 by norm_num, Real.log_one] at h0
    ext i
    fin_cases i
    exact h0
  refine ⟨fin_two_one_col_injective, fun i ↦ by fin_cases i <;> simp [y], hmax0, huniq, ?_⟩
  rintro ⟨β₀, hmax⟩
  have hmono := errata_logistic_loglik_literal_strictMono.2.2
  have hlt : paperLiteralLogisticLogLik X y (fun _ ↦ β₀ 0) <
      paperLiteralLogisticLogLik X y (fun _ ↦ β₀ 0 + 1) := hmono (lt_add_one (β₀ 0))
  have hβ₀ : β₀ = fun _ ↦ β₀ 0 := funext fun i ↦ by fin_cases i; rfl
  have hle : paperLiteralLogisticLogLik X y (fun _ ↦ β₀ 0 + 1) ≤
      paperLiteralLogisticLogLik X y β₀ := hmax (Set.mem_univ (fun _ ↦ β₀ 0 + 1))
  rw [← hβ₀] at hlt
  linarith

end LogisticLogLikErrata

/-! ### 4. Logistic IRLS Objective -/

section LogisticIRLSErrata

private lemma logisticWeightMatrix_fin2_zero :
    logisticWeightMatrix (Matrix.of ![![1], ![(1 : ℝ)]]) (0 : Fin 1 → ℝ) =
      (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mulVec_zero, logisticWeight_zero]

private lemma irlsWorkingResponse_fin2_zero :
    let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
    let y : Fin 2 → ℝ := ![1, 0]
    irlsWorkingResponse X y 0 = ![2, -2] := by
  intro X y
  have hlink : logisticLinkVec X 0 = fun _ ↦ 1 / 2 := by
    ext i
    rw [logisticLinkVec_apply, Matrix.mulVec_zero, Pi.zero_apply, Real.sigmoid_zero, one_div]
  rw [irlsWorkingResponse_def, Matrix.mulVec_zero, zero_add, logisticWeightMatrix_fin2_zero,
    smul_one_inv (by norm_num), Matrix.smul_mulVec, Matrix.one_mulVec, hlink]
  ext i
  fin_cases i <;> simp only [y, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] <;> norm_num

private lemma irlsObjective_fin2_eval (β : Fin 1 → ℝ) :
    let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
    let y : Fin 2 → ℝ := ![1, 0]
    let V : Matrix (Fin 2) (Fin 2) ℝ := logisticWeightMatrix X 0
    let Z : Fin 2 → ℝ := irlsWorkingResponse X y 0
    irlsObjective X Z V β = 2 + (β 0) ^ 2 / 2 := by
  intro X y V Z
  rw [irlsObjective_def, show Z = ![2, -2] from irlsWorkingResponse_fin2_zero,
    show V = (1 / 4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) from logisticWeightMatrix_fin2_zero,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  simp only [X, dotProduct, Fin.sum_univ_two, Pi.sub_apply, Matrix.mulVec, Fin.sum_univ_one,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
  ring

/-- Refutation of maximizing rather than minimizing the IRLS weighted least-squares objective: on
full-rank `X = Matrix.of ![![1], ![1]]`, binary responses `y = ![1, 0]`,
`V = logisticWeightMatrix X 0` (`V.PosDef`), and the genuine IRLS working response
`Z = irlsWorkingResponse X y 0` (`= ![2, -2]`), `irlsObjective X Z V` is globally minimized at
`irlsEstimate X Z V` and has no global maximizer on `Fin 1 → ℝ`. -/
theorem errata_logistic_irls_argmax_not_exists :
    let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
    let y : Fin 2 → ℝ := ![1, 0]
    let V : Matrix (Fin 2) (Fin 2) ℝ := logisticWeightMatrix X 0
    let Z : Fin 2 → ℝ := irlsWorkingResponse X y 0
    Function.Injective X.mulVec ∧ (∀ i : Fin 2, y i = 0 ∨ y i = 1) ∧ V.PosDef ∧
      IsMinOn (irlsObjective X Z V) Set.univ (irlsEstimate X Z V) ∧
      ¬ ∃ β₀ : Fin 1 → ℝ, IsMaxOn (irlsObjective X Z V) Set.univ β₀ := by
  intro X y V Z
  have hV : V.PosDef := logisticWeightMatrix_posDef X 0
  have hmin : IsMinOn (irlsObjective X Z V) Set.univ (irlsEstimate X Z V) :=
    (isMinOn_irlsObjective_iff fin_two_one_col_injective Z hV (irlsEstimate X Z V)).mpr rfl
  refine ⟨fin_two_one_col_injective, fun i ↦ by fin_cases i <;> simp [y], hV, hmin, ?_⟩
  rintro ⟨β₀, hmax⟩
  let β₁ : Fin 1 → ℝ := fun _ ↦ |β₀ 0| + 1
  have hle : irlsObjective X Z V β₁ ≤ irlsObjective X Z V β₀ := hmax (Set.mem_univ β₁)
  rw [irlsObjective_fin2_eval β₁, irlsObjective_fin2_eval β₀] at hle
  have hsq : (β₀ 0) ^ 2 < (|β₀ 0| + 1) ^ 2 := by
    rw [← sq_abs (β₀ 0)]
    nlinarith [abs_nonneg (β₀ 0)]
  change 2 + (|β₀ 0| + 1) ^ 2 / 2 ≤ 2 + (β₀ 0) ^ 2 / 2 at hle
  linarith

end LogisticIRLSErrata

/-! ### 5. Logistic Liu Asymptotic MSE -/

section LogisticLiuMSEErrata

/-- Misprinted Liu-type logistic MSE expression omitting the inverse on the leading `(H + k • 1)`
factor inside `Matrix.trace`, omitting the square on the bias norm, and substituting
`H⁻¹ *ᵥ (Xᵀ *ᵥ (V *ᵥ logisticLinkVec X βML))` in place of `β`. -/
noncomputable def paperLiteralLogisticLiuMSE {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (X : Matrix ι κ ℝ) (βML β : κ → ℝ) (k d : ℝ) : ℝ :=
  let H := weightedLogisticInfo X βML
  Matrix.trace ((H + k • 1) * (H - d • 1) * H⁻¹ * (H - d • 1) * (H + k • 1)⁻¹) +
    ‖(WithLp.toLp 2
      ((H + k • 1)⁻¹ *ᵥ ((H - d • 1) *ᵥ
        (H⁻¹ *ᵥ (Xᵀ *ᵥ (logisticWeightMatrix X βML *ᵥ logisticLinkVec X βML)))) - β) :
      EuclideanSpace ℝ κ)‖

/-- Definitional expansion of `paperLiteralLogisticLiuMSE`. -/
theorem paperLiteralLogisticLiuMSE_def {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (X : Matrix ι κ ℝ) (βML β : κ → ℝ) (k d : ℝ) :
    paperLiteralLogisticLiuMSE X βML β k d =
      let H := weightedLogisticInfo X βML
      Matrix.trace ((H + k • 1) * (H - d • 1) * H⁻¹ * (H - d • 1) * (H + k • 1)⁻¹) +
        ‖(WithLp.toLp 2
          ((H + k • 1)⁻¹ *ᵥ ((H - d • 1) *ᵥ
            (H⁻¹ *ᵥ (Xᵀ *ᵥ (logisticWeightMatrix X βML *ᵥ logisticLinkVec X βML)))) - β) :
          EuclideanSpace ℝ κ)‖ := by rfl

private lemma weightedLogisticInfo_fin2_zero :
    weightedLogisticInfo (Matrix.of ![![1], ![(1 : ℝ)]]) (0 : Fin 1 → ℝ) =
      (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j
  fin_cases i
  fin_cases j
  rw [weightedLogisticInfo_def, Matrix.mul_assoc, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.transpose_apply, logisticWeightMatrix_def, Matrix.mulVec, dotProduct,
    Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
    Pi.zero_apply, mul_zero, logisticWeight_zero, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul]
  norm_num

/-- Refutation of `paperLiteralLogisticLiuMSE` against the true asymptotic MSE `logisticLiuAsymMSE`:
on full-rank `X = Matrix.of ![![1], ![1]]`, `βML = 0`, `β = ![2]`, `k = 1`, and `d = 0`, both the
trace term (`1 / 2 ≠ 2 / 9`) and the full MSE (`7 / 3 ≠ 2`) disagree. -/
theorem errata_logistic_liu_mse_literal_ne :
    let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![1]]
    let βML : Fin 1 → ℝ := 0
    let β : Fin 1 → ℝ := ![2]
    let k : ℝ := 1
    let d : ℝ := 0
    let H := weightedLogisticInfo X βML
    Function.Injective X.mulVec ∧ H.PosDef ∧ (0 : ℝ) < k ∧
      Matrix.trace ((H + k • 1) * (H - d • 1) * H⁻¹ * (H - d • 1) * (H + k • 1)⁻¹) ≠
        Matrix.trace ((H + k • 1)⁻¹ * (H - d • 1) * H⁻¹ * (H - d • 1) * (H + k • 1)⁻¹) ∧
      paperLiteralLogisticLiuMSE X βML β k d ≠ logisticLiuAsymMSE X βML β k d := by
  intro X βML β k d H
  have hH_eq : H = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) :=
    weightedLogisticInfo_fin2_zero
  have hHpd : H.PosDef := weightedLogisticInfo_posDef fin_two_one_col_injective βML
  have hHk : H + k • (1 : Matrix (Fin 1) (Fin 1) ℝ) = (3 / 2 : ℝ) • 1 := by
    rw [hH_eq, ← add_smul]
    norm_num [k]
  have hHd : H - d • (1 : Matrix (Fin 1) (Fin 1) ℝ) = (1 / 2 : ℝ) • 1 := by
    rw [hH_eq]; simp [d]
  have hHinv : H⁻¹ = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hH_eq, smul_one_inv (by norm_num)]
    norm_num
  have hHkinv : (H + k • (1 : Matrix (Fin 1) (Fin 1) ℝ))⁻¹ =
      (2 / 3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hHk, smul_one_inv (by norm_num)]
    norm_num
  have htr_lit :
      Matrix.trace ((H + k • 1) * (H - d • 1) * H⁻¹ * (H - d • 1) * (H + k • 1)⁻¹) = 1 / 2 := by
    rw [hHkinv, hHk, hHd, hHinv]
    simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, Nat.cast_one, smul_eq_mul]
    norm_num
  have htr_true :
      Matrix.trace ((H + k • 1)⁻¹ * (H - d • 1) * H⁻¹ * (H - d • 1) * (H + k • 1)⁻¹) = 2 / 9 := by
    rw [hHkinv, hHd, hHinv]
    simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, Nat.cast_one, smul_eq_mul]
    norm_num
  have hbias_vec :
      (H + k • 1)⁻¹ *ᵥ ((H - d • 1) *ᵥ
        (H⁻¹ *ᵥ (Xᵀ *ᵥ (logisticWeightMatrix X βML *ᵥ logisticLinkVec X βML)))) - β =
        fun _ ↦ -(11 / 6 : ℝ) := by
    ext j
    fin_cases j
    rw [hHkinv, hHd, hHinv]
    simp only [Pi.sub_apply, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
    simp only [X, βML, β, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Fin.sum_univ_two,
      Matrix.transpose_apply, logisticWeightMatrix_def, logisticLinkVec_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Pi.zero_apply, mul_zero,
      logisticWeight_zero, Real.sigmoid_zero]
    norm_num
  have hnorm :
      ‖(WithLp.toLp 2 (fun _ : Fin 1 ↦ -(11 / 6 : ℝ)) : EuclideanSpace ℝ (Fin 1))‖ = 11 / 6 := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_one, norm_neg, Real.norm_eq_abs, sq_abs]
    exact Real.sqrt_sq (by norm_num)
  have hlit_val : paperLiteralLogisticLiuMSE X βML β k d = 7 / 3 := by
    rw [paperLiteralLogisticLiuMSE_def]
    dsimp only
    rw [htr_lit, hbias_vec, hnorm]
    norm_num
  have htrue_val : logisticLiuAsymMSE X βML β k d = 2 := by
    rw [logisticLiuAsymMSE_eq X βML β (by norm_num : (0 : ℝ) < k) d]
    change Matrix.trace ((H + k • 1)⁻¹ * (H - d • 1) * H⁻¹ * (H - d • 1) * (H + k • 1)⁻¹) +
        (k + d) ^ 2 * (((H + k • 1)⁻¹ *ᵥ β) ⬝ᵥ ((H + k • 1)⁻¹ *ᵥ β)) = 2
    rw [htr_true, hHkinv]
    simp only [dotProduct, Fin.sum_univ_one, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
      smul_eq_mul, β, Matrix.cons_val_zero, Fin.isValue, k, d]
    norm_num
  refine ⟨fin_two_one_col_injective, hHpd, by norm_num, ?_, ?_⟩
  · rw [htr_lit, htr_true]; norm_num
  · rw [hlit_val, htrue_val]; norm_num

end LogisticLiuMSEErrata

/-! ### 6. Dell--Clutter Observer Simulation Formula -/

section DellClutterErrata

private lemma memLp_rademacherBool_fst :
    MemLp (fun ω : Bool × Bool ↦ rademacherBool ω.1) 2 (fairBoolMeasure.prod fairBoolMeasure) := by
  refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (.of_forall fun ω ↦ ?_)
  cases ω.1 <;> simp

private lemma memLp_rademacherBool_snd :
    MemLp (fun ω : Bool × Bool ↦ rademacherBool ω.2) 2 (fairBoolMeasure.prod fairBoolMeasure) := by
  refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (.of_forall fun ω ↦ ?_)
  cases ω.2 <;> simp

/-- Refutation of the swapped-coefficient observer simulation formula
`Real.sqrt (1 - ρ ^ 2) * y + ρ * u`: on the independent Rademacher space
`(Bool × Bool, fairBoolMeasure.prod fairBoolMeasure)` at `ρ = 1`, the generated observer reduces
to `u` and has Pearson correlation `0 ≠ 1` with `y`. -/
theorem errata_dell_clutter_corr_false :
    let μ := fairBoolMeasure.prod fairBoolMeasure
    IndepFun (fun ω : Bool × Bool ↦ rademacherBool ω.1)
      (fun ω : Bool × Bool ↦ rademacherBool ω.2) μ ∧
      pearsonCorr
        (fun ω : Bool × Bool ↦
          Real.sqrt (1 - (1 : ℝ) ^ 2) * rademacherBool ω.1 + (1 : ℝ) * rademacherBool ω.2)
        (fun ω : Bool × Bool ↦ rademacherBool ω.1) μ = 0 ∧
      pearsonCorr
        (fun ω : Bool × Bool ↦
          Real.sqrt (1 - (1 : ℝ) ^ 2) * rademacherBool ω.1 + (1 : ℝ) * rademacherBool ω.2)
        (fun ω : Bool × Bool ↦ rademacherBool ω.1) μ ≠ 1 := by
  intro μ
  have hindep :
      IndepFun (fun ω : Bool × Bool ↦ rademacherBool ω.1)
        (fun ω : Bool × Bool ↦ rademacherBool ω.2) μ :=
    indepFun_prod (Measurable.of_discrete : Measurable rademacherBool)
      (Measurable.of_discrete : Measurable rademacherBool)
  have hR :
      (fun ω : Bool × Bool ↦
          Real.sqrt (1 - (1 : ℝ) ^ 2) * rademacherBool ω.1 + (1 : ℝ) * rademacherBool ω.2) =
        fun ω : Bool × Bool ↦ rademacherBool ω.2 := by
    ext ω
    norm_num
  have hcorr :
      pearsonCorr (fun ω : Bool × Bool ↦ rademacherBool ω.2)
        (fun ω : Bool × Bool ↦ rademacherBool ω.1) μ = 0 :=
    hindep.symm.pearsonCorr_eq_zero memLp_rademacherBool_snd memLp_rademacherBool_fst
  refine ⟨hindep, ?_, ?_⟩
  · rwa [hR]
  · rw [hR, hcorr]
    norm_num

/-- General Pearson correlation formula `√(1 - ρ ^ 2)` for the literal swapped-coefficient
Dell--Clutter observer generator `√(1 - ρ ^ 2) * y + ρ * u` when `y` and `u` are independent with
`0 < Var[y; P]`, `Var[u; P] = Var[y; P]`, and `|ρ| ≤ 1`. -/
theorem pearsonCorr_dellClutter_literal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {y u : Ω → ℝ} (hy : MemLp y 2 P) (hu : MemLp u 2 P) (hind : y ⟂ᵢ[P] u)
    (hvy_pos : 0 < Var[y; P]) (hvu : Var[u; P] = Var[y; P]) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    pearsonCorr (fun ω ↦ Real.sqrt (1 - ρ ^ 2) * y ω + ρ * u ω) y P =
      Real.sqrt (1 - ρ ^ 2) := by
  have hnonneg : 0 ≤ 1 - ρ ^ 2 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  have hfun : (fun ω ↦ Real.sqrt (1 - ρ ^ 2) * y ω + ρ * u ω) =
      Real.sqrt (1 - ρ ^ 2) • y + ρ • u := by
    ext ω; simp
  have hvar : Var[fun ω ↦ Real.sqrt (1 - ρ ^ 2) * y ω + ρ * u ω; P] = Var[y; P] := by
    rw [hfun, variance_add (hy.const_smul _) (hu.const_smul _), variance_smul, variance_smul,
      covariance_smul_left, covariance_smul_right, hind.covariance_eq_zero hy hu,
      Real.sq_sqrt hnonneg, hvu]
    ring
  have hcov : cov[fun ω ↦ Real.sqrt (1 - ρ ^ 2) * y ω + ρ * u ω, y; P] =
      Real.sqrt (1 - ρ ^ 2) * Var[y; P] := by
    rw [hfun, covariance_add_left (hy.const_smul (Real.sqrt (1 - ρ ^ 2))) (hu.const_smul ρ) hy,
      covariance_smul_left, covariance_smul_left, covariance_self hy.aemeasurable,
      hind.symm.covariance_eq_zero hu hy, mul_zero, add_zero]
  rw [pearsonCorr_def, hcov, hvar, Real.mul_self_sqrt hvy_pos.le,
    mul_div_cancel_right₀ _ hvy_pos.ne']

/-- Corrected Dell--Clutter observer simulation generator
`ρ * y ω + Real.sqrt (1 - ρ ^ 2) * u ω`. -/
noncomputable def dellClutterRepaired {Ω : Type*} (ρ : ℝ) (y u : Ω → ℝ) (ω : Ω) : ℝ :=
  ρ * y ω + Real.sqrt (1 - ρ ^ 2) * u ω

/-- Definitional expansion of `dellClutterRepaired`. -/
theorem dellClutterRepaired_def {Ω : Type*} (ρ : ℝ) (y u : Ω → ℝ) :
    dellClutterRepaired ρ y u = fun ω ↦ ρ * y ω + Real.sqrt (1 - ρ ^ 2) * u ω := by rfl

/-- Pointwise evaluation of `dellClutterRepaired`. -/
@[simp]
theorem dellClutterRepaired_apply {Ω : Type*} (ρ : ℝ) (y u : Ω → ℝ) (ω : Ω) :
    dellClutterRepaired ρ y u ω = ρ * y ω + Real.sqrt (1 - ρ ^ 2) * u ω := by rfl

/-- Variance preservation of `dellClutterRepaired` when `y` and `u` are independent with equal
variances and `|ρ| ≤ 1`. -/
theorem variance_dellClutterRepaired {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {y u : Ω → ℝ} (hy : MemLp y 2 P) (hu : MemLp u 2 P) (hind : y ⟂ᵢ[P] u)
    (hvu : Var[u; P] = Var[y; P]) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    Var[dellClutterRepaired ρ y u; P] = Var[y; P] := by
  have hnonneg : 0 ≤ 1 - ρ ^ 2 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  rw [show dellClutterRepaired ρ y u = ρ • y + Real.sqrt (1 - ρ ^ 2) • u from by ext ω; simp,
    variance_add (hy.const_smul _) (hu.const_smul _), variance_smul, variance_smul,
    covariance_smul_left, covariance_smul_right, hind.covariance_eq_zero hy hu,
    Real.sq_sqrt hnonneg, hvu]
  ring

/-- Unit variance of `dellClutterRepaired` for independent standardized variables when `|ρ| ≤ 1`. -/
theorem variance_dellClutterRepaired_eq_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {y u : Ω → ℝ} (hy : MemLp y 2 P) (hu : MemLp u 2 P) (hind : y ⟂ᵢ[P] u)
    (hvy : Var[y; P] = 1) (hvu : Var[u; P] = 1) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    Var[dellClutterRepaired ρ y u; P] = 1 := by
  rw [variance_dellClutterRepaired hy hu hind (hvu.trans hvy.symm) hρ, hvy]

/-- Exact target Pearson correlation `ρ` achieved by `dellClutterRepaired` for independent `y`
and `u` with `0 < Var[y; P]`, `Var[u; P] = Var[y; P]`, and `|ρ| ≤ 1`. -/
theorem pearsonCorr_dellClutterRepaired {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {y u : Ω → ℝ} (hy : MemLp y 2 P) (hu : MemLp u 2 P) (hind : y ⟂ᵢ[P] u)
    (hvy_pos : 0 < Var[y; P]) (hvu : Var[u; P] = Var[y; P]) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    pearsonCorr (dellClutterRepaired ρ y u) y P = ρ := by
  have hcov : cov[dellClutterRepaired ρ y u, y; P] = ρ * Var[y; P] := by
    rw [show dellClutterRepaired ρ y u = ρ • y + Real.sqrt (1 - ρ ^ 2) • u from by ext ω; simp,
      covariance_add_left (hy.const_smul ρ) (hu.const_smul (Real.sqrt (1 - ρ ^ 2))) hy,
      covariance_smul_left, covariance_smul_left, covariance_self hy.aemeasurable,
      hind.symm.covariance_eq_zero hu hy, mul_zero, add_zero]
  rw [pearsonCorr_def, hcov, variance_dellClutterRepaired hy hu hind hvu hρ,
    Real.mul_self_sqrt hvy_pos.le, mul_div_cancel_right₀ _ hvy_pos.ne']

end DellClutterErrata

end Papers.arxiv_2110_07851
