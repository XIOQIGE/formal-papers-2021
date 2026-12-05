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

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Independence.Basic

/-!
# Logistic Regression, IRLS, Ridge, Liu-Type Shrinkage, and Observer Generation

This module formalizes the logistic regression estimators, Newton--Raphson and iteratively
reweighted least-squares (IRLS) equations, logistic ridge and Liu-type shrinkage estimators,
tuning parameter positivity, asymptotic mean squared error (MSE) identities, and the
Zamanzade--Mahdizadeh binary-response external observer generator from Pearce and Hatefi
(*Multiple Observers Ranked Set Samples for Shrinkage Estimators*, `arXiv:2110.07851v1`,
Subsections 3.2, 4.2, and Section 5), under standard Lean axioms.

## Main declarations

- **Logistic link & log-likelihood**: `logisticLink`, `logisticLinkVec`, `logisticLogLik`, exact
  equivalence with `-∑ i, ProbabilityTheory.bernoulliNLL (y i) ((X *ᵥ β) i)`, and the exact
  negative-exponent shift identity.
- **Weights, Fisher information, gradient, Hessian & strict concavity**: `logisticWeight`,
  `logisticWeightMatrix`, `weightedLogisticInfo`, positive definiteness under full column rank,
  gradients `hasGradientAt_neg_logisticLogLik` and `hasGradientAt_logisticLogLik`, strict
  concavity `strictConcaveOn_logisticLogLik`, and Hessian derivative
  `hasFDerivAt_grad_logisticLogLik`.
- **Newton--Raphson & IRLS**: `logisticNRStep`, `irlsWorkingResponse`, `irlsObjective`,
  `irlsEstimate`, unique minimizer characterizations `isMinOn_irlsObjective_iff` and
  `isMinOn_irlsObjective_workingResponse_iff`, and exact equivalence
  `irlsEstimate_workingResponse_eq_nrStep`.
- **Logistic ridge, Liu-type shrinkage & asymptotic MSE**: `logisticRidgeEstimate`,
  `logisticLiuEstimate`, `logisticRidgeParam`, `weightedLogisticInfo_add_smul_posDef`,
  specializations at `d = 0` and `k = 0`, `logisticLiuMatrix`, `logisticLiuAsymMSE`,
  `logisticLiuAsymMSE_eq`, `logisticLiuAsymMSE_nonneg`, and a concrete `Fin 3 × Fin 2`
  non-vacuity witness.
- **Binary-response external observer generator**: `logisticObserverShift`,
  `logisticObserverGenerator`, `variance_logisticObserverGenerator`,
  `pearsonCorr_logisticObserverGenerator`, and a concrete `Bool × Bool` Rademacher witness
  `exists_logisticObserverGenerator_witness`.

## Source correspondence

* `arXiv:2110.07851v1` (`shrinkage_oct5.tex`, ``, ``, and
  Section 5): logistic link `\eqref{logistic}`, log-likelihood, Newton--Raphson step `\eqref{nr}`,
  logistic ridge estimators `\eqref{ridge_log}` and `\eqref{ridge_log_rss}`, Liu-type logistic
  estimators `\eqref{liu_log}` and `\eqref{liu_log_rss}`, ridge parameter `(p + 1) / (βML ⬝ᵥ βML)`,
  IRLS working response and weighted least-squares step (`\eqref{hosmer_rss}`), asymptotic MSE
  (`\eqref{mse_rss}`), and the Zamanzade--Mahdizadeh binary-response observer generator
  (`shrinkage_oct5.tex:969--974`).

## Formalization notes

See `Papers/arxiv_2110_07851/README.md` (`## Formalization Notes`) for modeling and formula notes
on `\eqref{ll-logistic}` (`shrinkage_oct5.tex:420--423`), `\eqref{hosmer_rss}`
(`shrinkage_oct5.tex:677`), and `\eqref{mse_rss}` (`shrinkage_oct5.tex:713--727`).
-/

public section

namespace Papers.arxiv_2110_07851

open scoped Matrix

/-! ### Logistic link and true log-likelihood -/

section LogisticLinkAndLikelihood

variable {ι κ : Type*} [Fintype κ]

/-- The binary logistic link function `1 / (1 + exp (- x ⬝ᵥ β))` evaluated as `Real.sigmoid`. -/
noncomputable def logisticLink (x β : κ → ℝ) : ℝ := Real.sigmoid (x ⬝ᵥ β)

/-- Definitional expansion of `logisticLink`. -/
theorem logisticLink_def (x β : κ → ℝ) :
    logisticLink x β = Real.sigmoid (x ⬝ᵥ β) := by rfl

/-- Explicit exponential ratio formula for the logistic link. -/
theorem logisticLink_eq_inv_one_add_exp (x β : κ → ℝ) :
    logisticLink x β = 1 / (1 + Real.exp (-(x ⬝ᵥ β))) := by
  rw [logisticLink_def, Real.sigmoid_def, one_div]

/-- Positivity of the logistic link: `0 < logisticLink x β`. -/
theorem logisticLink_pos (x β : κ → ℝ) : 0 < logisticLink x β := Real.sigmoid_pos _

/-- Strict upper bound on the logistic link: `logisticLink x β < 1`. -/
theorem logisticLink_lt_one (x β : κ → ℝ) : logisticLink x β < 1 := Real.sigmoid_lt_one _

/-- Vector of fitted logistic link probabilities across observations `i : ι`. -/
noncomputable def logisticLinkVec (X : Matrix ι κ ℝ) (β : κ → ℝ) (i : ι) : ℝ :=
  Real.sigmoid ((X *ᵥ β) i)

/-- Definitional expansion of `logisticLinkVec`. -/
theorem logisticLinkVec_def (X : Matrix ι κ ℝ) (β : κ → ℝ) :
    logisticLinkVec X β = fun i ↦ Real.sigmoid ((X *ᵥ β) i) := by rfl

/-- Coordinatewise evaluation of `logisticLinkVec`. -/
@[simp]
theorem logisticLinkVec_apply (X : Matrix ι κ ℝ) (β : κ → ℝ) (i : ι) :
    logisticLinkVec X β i = Real.sigmoid ((X *ᵥ β) i) := by rfl

/-- Agreement between the `i`-th entry of `logisticLinkVec` and `logisticLink` on row `i`. -/
theorem logisticLinkVec_eq_logisticLink (X : Matrix ι κ ℝ) (β : κ → ℝ) (i : ι) :
    logisticLinkVec X β i = logisticLink (X i) β := by rfl

/-- Exact Bernoulli logistic log-likelihood
`∑ i, (y i * (X *ᵥ β) i - Real.log (1 + Real.exp ((X *ᵥ β) i)))`. -/
noncomputable def logisticLogLik [Fintype ι] (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) : ℝ :=
  ∑ i : ι, (y i * (X *ᵥ β) i - Real.log (1 + Real.exp ((X *ᵥ β) i)))

/-- Definitional expansion of `logisticLogLik`. -/
theorem logisticLogLik_def [Fintype ι] (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) :
    logisticLogLik X y β =
      ∑ i : ι, (y i * (X *ᵥ β) i - Real.log (1 + Real.exp ((X *ᵥ β) i))) := by rfl

/-- Relation between `logisticLogLik` and `ProbabilityTheory.bernoulliNLL`:
`logisticLogLik X y β = - ∑ i, ProbabilityTheory.bernoulliNLL (y i) ((X *ᵥ β) i)`. -/
theorem logisticLogLik_eq_neg_sum_bernoulliNLL [Fintype ι] (X : Matrix ι κ ℝ) (y : ι → ℝ)
    (β : κ → ℝ) :
    logisticLogLik X y β =
      - ∑ i : ι, PaperLib.ProbabilityTheory.bernoulliNLL (y i) ((X *ᵥ β) i) := by
  rw [logisticLogLik_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PaperLib.ProbabilityTheory.bernoulliNLL_eq_neg_mul_add_log_one_add_exp]
  ring

/-- Negative-exponent form of the exact logistic log-likelihood, highlighting the `(y i - 1)`
linear coefficient. -/
theorem logisticLogLik_eq_sub_neg_exp [Fintype ι] (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) :
    logisticLogLik X y β =
      ∑ i : ι, (-Real.log (1 + Real.exp (-(X *ᵥ β) i)) + (y i - 1) * (X *ᵥ β) i) := by
  rw [logisticLogLik_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  set η : ℝ := (X *ᵥ β) i
  have hpos : 0 < 1 + Real.exp (-η) := by positivity
  have hfac : 1 + Real.exp η = Real.exp η * (1 + Real.exp (-η)) := by
    rw [mul_add, mul_one, ← Real.exp_add, add_neg_cancel, Real.exp_zero, add_comm]
  rw [hfac, Real.log_mul (Real.exp_ne_zero η) hpos.ne', Real.log_exp]
  ring

end LogisticLinkAndLikelihood

/-! ### IRLS weights, Fisher information, gradient, Hessian, and strict concavity -/

section WeightsInfoAndDerivatives

/-- Logistic variance weight `Real.sigmoid η * (1 - Real.sigmoid η)`. -/
noncomputable def logisticWeight (η : ℝ) : ℝ := Real.sigmoid η * (1 - Real.sigmoid η)

/-- Definitional expansion of `logisticWeight`. -/
theorem logisticWeight_def (η : ℝ) :
    logisticWeight η = Real.sigmoid η * (1 - Real.sigmoid η) := by rfl

/-- Exponential ratio form `Real.exp η * (1 + Real.exp η)⁻¹ ^ 2` of `logisticWeight`. -/
theorem logisticWeight_eq_exp_div (η : ℝ) :
    logisticWeight η = Real.exp η * (1 + Real.exp η)⁻¹ ^ 2 := by
  have h1 : 1 - Real.sigmoid η = (1 + Real.exp η)⁻¹ := by
    rw [← Real.sigmoid_neg, Real.sigmoid_def, neg_neg]
  have h2 : Real.sigmoid η = Real.exp η / (1 + Real.exp η) := by
    rw [Real.sigmoid_def, Real.exp_neg]; field_simp; ring
  rw [logisticWeight_def, h1, h2]
  ring

/-- Strict positivity of the logistic variance weight. -/
theorem logisticWeight_pos (η : ℝ) : 0 < logisticWeight η :=
  mul_pos (Real.sigmoid_pos η) (sub_pos.mpr (Real.sigmoid_lt_one η))

variable {ι κ : Type*}

/-- Diagonal IRLS weight matrix `V` with diagonal entries `logisticWeight ((X *ᵥ β) i)`. -/
noncomputable def logisticWeightMatrix [DecidableEq ι] [Fintype κ] (X : Matrix ι κ ℝ)
    (β : κ → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal fun i ↦ logisticWeight ((X *ᵥ β) i)

/-- Definitional expansion of `logisticWeightMatrix`. -/
theorem logisticWeightMatrix_def [DecidableEq ι] [Fintype κ] (X : Matrix ι κ ℝ) (β : κ → ℝ) :
    logisticWeightMatrix X β = Matrix.diagonal fun i ↦ logisticWeight ((X *ᵥ β) i) := by rfl

/-- Entrywise characterization of the diagonal IRLS weight matrix. -/
@[simp]
theorem logisticWeightMatrix_apply [DecidableEq ι] [Fintype κ] (X : Matrix ι κ ℝ) (β : κ → ℝ)
    (i j : ι) :
    logisticWeightMatrix X β i j = if i = j then logisticWeight ((X *ᵥ β) i) else 0 := by
  rw [logisticWeightMatrix_def, Matrix.diagonal_apply]

/-- Symmetry of `logisticWeightMatrix X β`. -/
theorem logisticWeightMatrix_isSymm [DecidableEq ι] [Fintype κ] (X : Matrix ι κ ℝ) (β : κ → ℝ) :
    (logisticWeightMatrix X β).IsSymm := by
  rw [logisticWeightMatrix_def]
  exact Matrix.isSymm_diagonal _

/-- Positive definiteness of the diagonal IRLS weight matrix. -/
theorem logisticWeightMatrix_posDef [DecidableEq ι] [Fintype κ] (X : Matrix ι κ ℝ) (β : κ → ℝ) :
    (logisticWeightMatrix X β).PosDef := by
  rw [logisticWeightMatrix_def]
  exact Matrix.PosDef.diagonal fun i ↦ logisticWeight_pos ((X *ᵥ β) i)

/-- Weighted Fisher information matrix `Xᵀ * logisticWeightMatrix X β * X`. -/
noncomputable def weightedLogisticInfo [Fintype ι] [DecidableEq ι] [Fintype κ] (X : Matrix ι κ ℝ)
    (β : κ → ℝ) : Matrix κ κ ℝ :=
  Xᵀ * logisticWeightMatrix X β * X

/-- Definitional expansion of `weightedLogisticInfo`. -/
theorem weightedLogisticInfo_def [Fintype ι] [DecidableEq ι] [Fintype κ] (X : Matrix ι κ ℝ)
    (β : κ → ℝ) :
    weightedLogisticInfo X β = Xᵀ * logisticWeightMatrix X β * X := by rfl

/-- Symmetry of the weighted Fisher information matrix. -/
theorem weightedLogisticInfo_isSymm [Fintype ι] [DecidableEq ι] [Fintype κ] (X : Matrix ι κ ℝ)
    (β : κ → ℝ) :
    (weightedLogisticInfo X β).IsSymm := by
  rw [Matrix.IsSymm, weightedLogisticInfo_def, Matrix.transpose_mul, Matrix.transpose_mul,
    (logisticWeightMatrix_isSymm X β).eq, Matrix.transpose_transpose, Matrix.mul_assoc]

/-- Positive semidefiniteness of `weightedLogisticInfo X β` for every design matrix `X`. -/
theorem weightedLogisticInfo_posSemidef [Fintype ι] [DecidableEq ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (β : κ → ℝ) :
    (weightedLogisticInfo X β).PosSemidef := by
  have hV : (logisticWeightMatrix X β).PosSemidef :=
    (logisticWeightMatrix_posDef X β).posSemidef
  simpa only [weightedLogisticInfo_def, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose] using hV.conjTranspose_mul_mul_same X

/-- Positive definiteness of `weightedLogisticInfo X β` under full column rank
`Function.Injective X.mulVec`. -/
theorem weightedLogisticInfo_posDef [Fintype ι] [DecidableEq ι] [Fintype κ] {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) (β : κ → ℝ) :
    (weightedLogisticInfo X β).PosDef := by
  have hinj : Function.Injective Xᵀ.vecMul := by
    intro u v huv; apply hX; simpa only [Matrix.vecMul_transpose] using huv
  simpa only [weightedLogisticInfo_def, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose] using
    (logisticWeightMatrix_posDef X β).mul_mul_conjTranspose_same hinj

private lemma inner_row_toLp_eq_mulVec [Fintype κ] (X : Matrix ι κ ℝ) (β : EuclideanSpace ℝ κ)
    (i : ι) :
    inner ℝ (WithLp.toLp 2 (X i) : EuclideanSpace ℝ κ) β = (X *ᵥ β.ofLp) i := by
  rw [PiLp.inner_apply, Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial]
  exact mul_comm (β j) (X i j)

/-- Gradient of the negative logistic log-likelihood on `EuclideanSpace ℝ κ`. -/
theorem hasGradientAt_neg_logisticLogLik [Fintype ι] [Fintype κ] (X : Matrix ι κ ℝ) (y : ι → ℝ)
    (β : EuclideanSpace ℝ κ) :
    HasGradientAt (fun θ : EuclideanSpace ℝ κ ↦ -logisticLogLik X y θ.ofLp)
      (WithLp.toLp 2 (Xᵀ *ᵥ (logisticLinkVec X β.ofLp - y))) β := by
  have hfun :
      (fun θ : EuclideanSpace ℝ κ ↦ -logisticLogLik X y θ.ofLp) =
        PaperLib.ProbabilityTheory.ridgeSumBernoulliNLL Finset.univ y
          (fun i ↦ (WithLp.toLp 2 (X i) : EuclideanSpace ℝ κ)) 0 := by
    ext θ
    rw [logisticLogLik_eq_neg_sum_bernoulliNLL, neg_neg,
      PaperLib.ProbabilityTheory.ridgeSumBernoulliNLL_def, zero_div, zero_mul, add_zero]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_row_toLp_eq_mulVec]
  have hgrad :
      (∑ i : ι,
          (Real.sigmoid (inner ℝ (WithLp.toLp 2 (X i) : EuclideanSpace ℝ κ) β) - y i) •
            (WithLp.toLp 2 (X i) : EuclideanSpace ℝ κ)) + (0 : ℝ) • β =
        WithLp.toLp 2 (Xᵀ *ᵥ (logisticLinkVec X β.ofLp - y)) := by
    rw [zero_smul, add_zero]
    apply PiLp.ext
    intro k
    change (∑ i : ι,
        (Real.sigmoid (inner ℝ (WithLp.toLp 2 (X i) : EuclideanSpace ℝ κ) β) - y i) •
          (WithLp.toLp 2 (X i) : EuclideanSpace ℝ κ)).ofLp k =
      (WithLp.toLp 2 (Xᵀ *ᵥ (logisticLinkVec X β.ofLp - y))).ofLp k
    rw [WithLp.ofLp_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul,
      inner_row_toLp_eq_mulVec, logisticLinkVec_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Pi.sub_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfun, ← hgrad]
  exact PaperLib.ProbabilityTheory.hasGradientAt_ridgeSumBernoulliNLL Finset.univ y
    (fun i ↦ (WithLp.toLp 2 (X i) : EuclideanSpace ℝ κ)) 0 β

/-- Gradient of the logistic log-likelihood on `EuclideanSpace ℝ κ`. -/
theorem hasGradientAt_logisticLogLik [Fintype ι] [Fintype κ] (X : Matrix ι κ ℝ) (y : ι → ℝ)
    (β : EuclideanSpace ℝ κ) :
    HasGradientAt (fun θ : EuclideanSpace ℝ κ ↦ logisticLogLik X y θ.ofLp)
      (WithLp.toLp 2 (Xᵀ *ᵥ (y - logisticLinkVec X β.ofLp))) β := by
  have hneg :
      HasGradientAt (-fun θ : EuclideanSpace ℝ κ ↦ -logisticLogLik X y θ.ofLp)
        (-(WithLp.toLp 2 (Xᵀ *ᵥ (logisticLinkVec X β.ofLp - y)))) β := by
    have h0 := (hasGradientAt_neg_logisticLogLik X y β).neg
    rwa [← map_neg] at h0
  have hfun :
      (-fun θ : EuclideanSpace ℝ κ ↦ -logisticLogLik X y θ.ofLp) =
        fun θ : EuclideanSpace ℝ κ ↦ logisticLogLik X y θ.ofLp := by
    ext θ; simp
  have hgrad :
      -(WithLp.toLp 2 (Xᵀ *ᵥ (logisticLinkVec X β.ofLp - y))) =
        WithLp.toLp 2 (Xᵀ *ᵥ (y - logisticLinkVec X β.ofLp)) := by
    apply PiLp.ext; intro k
    change (-(WithLp.toLp 2 (Xᵀ *ᵥ (logisticLinkVec X β.ofLp - y)))).ofLp k =
      (WithLp.toLp 2 (Xᵀ *ᵥ (y - logisticLinkVec X β.ofLp))).ofLp k
    rw [WithLp.ofLp_neg, WithLp.ofLp_toLp, WithLp.ofLp_toLp]
    simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.sub_apply]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rwa [hfun, hgrad] at hneg

/-- Global strict concavity of the logistic log-likelihood under full column rank. -/
theorem strictConcaveOn_logisticLogLik [Fintype ι] [Fintype κ] {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) (y : ι → ℝ) :
    StrictConcaveOn ℝ Set.univ (fun β : κ → ℝ ↦ logisticLogLik X y β) := by
  have hneg : StrictConvexOn ℝ Set.univ (fun β : κ → ℝ ↦ -logisticLogLik X y β) := by
    refine ⟨convex_univ, fun β₁ _ β₂ _ hne a b ha hb hab ↦ ?_⟩
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp (hX.ne hne)
    have hlin (i : ι) :
        (X *ᵥ (a • β₁ + b • β₂)) i = a • (X *ᵥ β₁) i + b • (X *ᵥ β₂) i := by
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
        Pi.smul_apply]
    have hsum_conv : ∀ i : ι,
        PaperLib.ProbabilityTheory.bernoulliNLL (y i) ((X *ᵥ (a • β₁ + b • β₂)) i) ≤
          a * PaperLib.ProbabilityTheory.bernoulliNLL (y i) ((X *ᵥ β₁) i) +
            b * PaperLib.ProbabilityTheory.bernoulliNLL (y i) ((X *ᵥ β₂) i) := fun i ↦ by
      rw [hlin i]
      exact (PaperLib.ProbabilityTheory.convexOn_univ_bernoulliNLL (y i)).2 (Set.mem_univ _)
        (Set.mem_univ _) ha.le hb.le hab
    have hi₀_lt :
        PaperLib.ProbabilityTheory.bernoulliNLL (y i₀) ((X *ᵥ (a • β₁ + b • β₂)) i₀) <
          a * PaperLib.ProbabilityTheory.bernoulliNLL (y i₀) ((X *ᵥ β₁) i₀) +
            b * PaperLib.ProbabilityTheory.bernoulliNLL (y i₀) ((X *ᵥ β₂) i₀) := by
      rw [hlin i₀]
      exact (PaperLib.ProbabilityTheory.strictConvexOn_univ_bernoulliNLL (y i₀)).2
        (Set.mem_univ _) (Set.mem_univ _) hi₀ ha hb hab
    simp_rw [logisticLogLik_eq_neg_sum_bernoulliNLL, neg_neg, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_lt_sum (fun i _ ↦ hsum_conv i) ⟨i₀, Finset.mem_univ i₀, hi₀_lt⟩
  have hfun :
      (-fun β : κ → ℝ ↦ -logisticLogLik X y β) = fun β : κ → ℝ ↦ logisticLogLik X y β := by
    ext β; simp
  have hconc := hneg.neg
  rwa [hfun] at hconc

/-- Exact Fréchet derivative of the logistic score map at `β`, equal to
`-(weightedLogisticInfo X β.ofLp).toEuclideanLin.toContinuousLinearMap`. -/
theorem hasFDerivAt_grad_logisticLogLik [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : EuclideanSpace ℝ κ) :
    HasFDerivAt
      (fun θ : EuclideanSpace ℝ κ ↦ WithLp.toLp 2 (Xᵀ *ᵥ (y - logisticLinkVec X θ.ofLp)))
      (-(weightedLogisticInfo X β.ofLp).toEuclideanLin.toContinuousLinearMap) β := by
  let a : ι → EuclideanSpace ℝ κ := fun i ↦ WithLp.toLp 2 (X i)
  have hfun :
      (∑ i : ι, fun θ : EuclideanSpace ℝ κ ↦ (y i - Real.sigmoid (inner ℝ (a i) θ)) • a i) =
        fun θ : EuclideanSpace ℝ κ ↦ WithLp.toLp 2 (Xᵀ *ᵥ (y - logisticLinkVec X θ.ofLp)) := by
    ext θ k
    rw [Finset.sum_apply, WithLp.ofLp_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, WithLp.ofLp_smul, smul_eq_mul,
      inner_row_toLp_eq_mulVec, logisticLinkVec_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply, Pi.sub_apply, a]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hterm : ∀ i ∈ (Finset.univ : Finset ι),
      HasFDerivAt (fun θ : EuclideanSpace ℝ κ ↦ (y i - Real.sigmoid (inner ℝ (a i) θ)) • a i)
        ((-logisticWeight (inner ℝ (a i) β) • innerSL ℝ (a i)).smulRight (a i)) β := by
    intro i _
    have hinner : HasFDerivAt (fun θ : EuclideanSpace ℝ κ ↦ inner ℝ (a i) θ) (innerSL ℝ (a i)) β :=
      (innerSL ℝ (a i)).hasFDerivAt
    have hsig : HasDerivAt (fun η : ℝ ↦ y i - Real.sigmoid η)
        (-logisticWeight (inner ℝ (a i) β)) (inner ℝ (a i) β) := by
      rw [logisticWeight_def]
      exact (Real.hasDerivAt_sigmoid (inner ℝ (a i) β)).const_sub (y i)
    exact (hsig.comp_hasFDerivAt β hinner).smul_const (a i)
  have hsum := HasFDerivAt.sum hterm
  have hderiv :
      (∑ i : ι, (-logisticWeight (inner ℝ (a i) β) • innerSL ℝ (a i)).smulRight (a i)) =
        -(weightedLogisticInfo X β.ofLp).toEuclideanLin.toContinuousLinearMap := by
    ext v k
    rw [FunLike.coe_sum, Finset.sum_apply, WithLp.ofLp_sum, FunLike.coe_neg, Pi.neg_apply,
      WithLp.ofLp_neg]
    simp only [Finset.sum_apply, ContinuousLinearMap.smulRight_apply, smul_apply,
      innerSL_apply_apply, smul_eq_mul, Pi.smul_apply, WithLp.ofLp_smul,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      inner_row_toLp_eq_mulVec, a]
    have hrhs : (weightedLogisticInfo X β.ofLp *ᵥ v.ofLp) k =
        ∑ i : ι, (logisticWeight ((X *ᵥ β.ofLp) i) * (X *ᵥ v.ofLp) i) * X i k := by
      rw [weightedLogisticInfo_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
        ← Matrix.mulVec_mulVec, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [logisticWeightMatrix_def, Matrix.mulVec_diagonal, Matrix.transpose_apply]
      ring
    rw [Pi.neg_apply, hrhs, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hfun, hderiv] at hsum
  exact hsum

end WeightsInfoAndDerivatives

/-! ### Newton--Raphson step and IRLS equivalence -/

section NewtonRaphsonAndIRLS

variable {ι κ : Type*}

/-- One Newton--Raphson step for maximizing the logistic log-likelihood:
`β + (weightedLogisticInfo X β)⁻¹ *ᵥ (Xᵀ *ᵥ (y - logisticLinkVec X β))`. -/
noncomputable def logisticNRStep [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) : κ → ℝ :=
  β + (weightedLogisticInfo X β)⁻¹ *ᵥ (Xᵀ *ᵥ (y - logisticLinkVec X β))

/-- Definitional expansion of `logisticNRStep`. -/
theorem logisticNRStep_def [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) :
    logisticNRStep X y β =
      β + (weightedLogisticInfo X β)⁻¹ *ᵥ (Xᵀ *ᵥ (y - logisticLinkVec X β)) := by rfl

/-- IRLS working response vector
`Z = X *ᵥ β + (logisticWeightMatrix X β)⁻¹ *ᵥ (y - logisticLinkVec X β)`. -/
noncomputable def irlsWorkingResponse [Fintype ι] [DecidableEq ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) : ι → ℝ :=
  X *ᵥ β + (logisticWeightMatrix X β)⁻¹ *ᵥ (y - logisticLinkVec X β)

/-- Definitional expansion of `irlsWorkingResponse`. -/
theorem irlsWorkingResponse_def [Fintype ι] [DecidableEq ι] [Fintype κ]
    (X : Matrix ι κ ℝ) (y : ι → ℝ) (β : κ → ℝ) :
    irlsWorkingResponse X y β =
      X *ᵥ β + (logisticWeightMatrix X β)⁻¹ *ᵥ (y - logisticLinkVec X β) := by rfl

/-- Weighted least-squares objective `(Z - X *ᵥ β) ⬝ᵥ (V *ᵥ (Z - X *ᵥ β))` minimized at each
IRLS step. -/
noncomputable def irlsObjective [Fintype ι] [Fintype κ] (X : Matrix ι κ ℝ) (Z : ι → ℝ)
    (V : Matrix ι ι ℝ) (β : κ → ℝ) : ℝ :=
  (Z - X *ᵥ β) ⬝ᵥ (V *ᵥ (Z - X *ᵥ β))

/-- Definitional expansion of `irlsObjective`. -/
theorem irlsObjective_def [Fintype ι] [Fintype κ] (X : Matrix ι κ ℝ) (Z : ι → ℝ)
    (V : Matrix ι ι ℝ) (β : κ → ℝ) :
    irlsObjective X Z V β = (Z - X *ᵥ β) ⬝ᵥ (V *ᵥ (Z - X *ᵥ β)) := by rfl

/-- Closed-form weighted least-squares estimator `(Xᵀ * V * X)⁻¹ *ᵥ ((Xᵀ * V) *ᵥ Z)`. -/
noncomputable def irlsEstimate [Fintype ι] [Fintype κ] [DecidableEq κ] (X : Matrix ι κ ℝ)
    (Z : ι → ℝ) (V : Matrix ι ι ℝ) : κ → ℝ :=
  (Xᵀ * V * X)⁻¹ *ᵥ ((Xᵀ * V) *ᵥ Z)

/-- Definitional expansion of `irlsEstimate`. -/
theorem irlsEstimate_def [Fintype ι] [Fintype κ] [DecidableEq κ] (X : Matrix ι κ ℝ) (Z : ι → ℝ)
    (V : Matrix ι ι ℝ) :
    irlsEstimate X Z V = (Xᵀ * V * X)⁻¹ *ᵥ ((Xᵀ * V) *ᵥ Z) := by rfl

private lemma weighted_gram_posDef [Fintype ι] [Fintype κ] {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) {V : Matrix ι ι ℝ} (hV : V.PosDef) :
    (Xᵀ * V * X).PosDef := by
  have hinj : Function.Injective Xᵀ.vecMul := by
    intro u v huv; apply hX; simpa only [Matrix.vecMul_transpose] using huv
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
    hV.mul_mul_conjTranspose_same hinj

/-- When `V` is positive definite and `X` has full column rank, `irlsEstimate X Z V` is the unique
global minimizer of `irlsObjective X Z V`. -/
theorem isMinOn_irlsObjective_iff [Fintype ι] [Fintype κ] [DecidableEq κ] {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) (Z : ι → ℝ) {V : Matrix ι ι ℝ} (hV : V.PosDef)
    (β : κ → ℝ) :
    IsMinOn (irlsObjective X Z V) Set.univ β ↔ β = irlsEstimate X Z V := by
  set βhat : κ → ℝ := irlsEstimate X Z V
  have hG : (Xᵀ * V * X).PosDef := weighted_gram_posDef hX hV
  have hGunit : IsUnit (Xᵀ * V * X).det := (Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit
  have hVsym : Vᵀ = V := hV.isHermitian
  have hnorm : (Xᵀ * V * X) *ᵥ βhat = (Xᵀ * V) *ᵥ Z := by
    rw [show βhat = (Xᵀ * V * X)⁻¹ *ᵥ ((Xᵀ * V) *ᵥ Z) from irlsEstimate_def X Z V,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hGunit, Matrix.one_mulVec]
  have hexpand : ∀ γ : κ → ℝ,
      irlsObjective X Z V γ =
        irlsObjective X Z V βhat + (X *ᵥ (γ - βhat)) ⬝ᵥ (V *ᵥ (X *ᵥ (γ - βhat))) := by
    intro γ
    set r : ι → ℝ := Z - X *ᵥ βhat
    set w : ι → ℝ := X *ᵥ (γ - βhat)
    have hZ : Z - X *ᵥ γ = r - w := by
      rw [show w = X *ᵥ γ - X *ᵥ βhat from Matrix.mulVec_sub X γ βhat]
      ext i; simp [r]
    have horth : w ⬝ᵥ (V *ᵥ r) = 0 := by
      change (X *ᵥ (γ - βhat)) ⬝ᵥ (V *ᵥ (Z - X *ᵥ βhat)) = 0
      rw [← Matrix.vecMul_transpose, ← Matrix.dotProduct_mulVec, Matrix.mulVec_sub,
        Matrix.mulVec_sub, Matrix.mulVec_mulVec Z Xᵀ V,
        Matrix.mulVec_mulVec (X *ᵥ βhat) Xᵀ V, Matrix.mulVec_mulVec βhat (Xᵀ * V) X,
        hnorm, sub_self, dotProduct_zero]
    have hsym_cross : r ⬝ᵥ (V *ᵥ w) = w ⬝ᵥ (V *ᵥ r) := by
      calc r ⬝ᵥ (V *ᵥ w) = (r ᵥ* V) ⬝ᵥ w := Matrix.dotProduct_mulVec r V w
        _ = (Vᵀ *ᵥ r) ⬝ᵥ w := by rw [← Matrix.mulVec_transpose]
        _ = (V *ᵥ r) ⬝ᵥ w := by rw [hVsym]
        _ = w ⬝ᵥ (V *ᵥ r) := dotProduct_comm _ _
    rw [irlsObjective_def, irlsObjective_def, hZ, Matrix.mulVec_sub]
    simp only [dotProduct_sub, sub_dotProduct, hsym_cross, horth, show Z - X *ᵥ βhat = r from rfl]
    ring
  have hmin0 : IsMinOn (irlsObjective X Z V) Set.univ βhat := by
    intro γ _
    change irlsObjective X Z V βhat ≤ irlsObjective X Z V γ
    rw [hexpand γ]
    exact le_add_of_nonneg_right (hV.posSemidef.dotProduct_mulVec_nonneg _)
  constructor
  · intro hmin
    have hle : irlsObjective X Z V β ≤ irlsObjective X Z V βhat := hmin (Set.mem_univ _)
    rw [hexpand β] at hle
    have hquad_le : (X *ᵥ (β - βhat)) ⬝ᵥ (V *ᵥ (X *ᵥ (β - βhat))) ≤ 0 := by linarith
    have hzero : X *ᵥ (β - βhat) = 0 := by
      by_contra hne
      have hpos : 0 < (X *ᵥ (β - βhat)) ⬝ᵥ (V *ᵥ (X *ᵥ (β - βhat))) := by
        simpa only [star_trivial] using hV.dotProduct_mulVec_pos hne
      linarith
    exact sub_eq_zero.mp (hX (by rwa [Matrix.mulVec_zero]))
  · rintro rfl; exact hmin0

/-- Equivalence of one IRLS weighted least-squares step with one Newton--Raphson step under full
column rank. -/
theorem irlsEstimate_workingResponse_eq_nrStep [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) (y : ι → ℝ)
    (β : κ → ℝ) :
    irlsEstimate X (irlsWorkingResponse X y β) (logisticWeightMatrix X β) =
      logisticNRStep X y β := by
  set V : Matrix ι ι ℝ := logisticWeightMatrix X β
  set H : Matrix κ κ ℝ := weightedLogisticInfo X β
  have hVunit : IsUnit V.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (logisticWeightMatrix_posDef X β).isUnit
  have hHunit : IsUnit H.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (weightedLogisticInfo_posDef hX β).isUnit
  have hVZ :
      V *ᵥ irlsWorkingResponse X y β = V *ᵥ (X *ᵥ β) + (y - logisticLinkVec X β) := by
    rw [irlsWorkingResponse_def, Matrix.mulVec_add,
      show logisticWeightMatrix X β = V from rfl,
      Matrix.mulVec_mulVec (y - logisticLinkVec X β) V V⁻¹,
      Matrix.mul_nonsing_inv _ hVunit, Matrix.one_mulVec]
  rw [irlsEstimate_def, logisticNRStep_def]
  change H⁻¹ *ᵥ ((Xᵀ * V) *ᵥ irlsWorkingResponse X y β) =
    β + H⁻¹ *ᵥ (Xᵀ *ᵥ (y - logisticLinkVec X β))
  rw [← Matrix.mulVec_mulVec (irlsWorkingResponse X y β) Xᵀ V, hVZ, Matrix.mulVec_add,
    Matrix.mulVec_add, Matrix.mulVec_mulVec (X *ᵥ β) Xᵀ V, Matrix.mulVec_mulVec β (Xᵀ * V) X,
    show Xᵀ * V * X = H from rfl, Matrix.mulVec_mulVec β H⁻¹ H,
    Matrix.nonsing_inv_mul _ hHunit, Matrix.one_mulVec]

/-- Unique global minimizer of the IRLS objective at the working response is the Newton--Raphson
update `logisticNRStep X y β`. -/
theorem isMinOn_irlsObjective_workingResponse_iff [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) (y : ι → ℝ)
    (β β' : κ → ℝ) :
    IsMinOn (irlsObjective X (irlsWorkingResponse X y β) (logisticWeightMatrix X β))
      Set.univ β' ↔ β' = logisticNRStep X y β := by
  rw [isMinOn_irlsObjective_iff hX _ (logisticWeightMatrix_posDef X β),
    irlsEstimate_workingResponse_eq_nrStep hX y β]

/-- Equivalence between `logisticNRStep` and `β - (-H)⁻¹ *ᵥ (Xᵀ *ᵥ (y - logisticLinkVec X β))`,
where `-H = -weightedLogisticInfo X β` is the Hessian matrix of `logisticLogLik`. -/
theorem logisticNRStep_eq_sub_neg_hessian_inv_mulVec [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) (y : ι → ℝ)
    (β : κ → ℝ) :
    logisticNRStep X y β =
      β - (-(weightedLogisticInfo X β))⁻¹ *ᵥ (Xᵀ *ᵥ (y - logisticLinkVec X β)) := by
  have hHunit : IsUnit (weightedLogisticInfo X β).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (weightedLogisticInfo_posDef hX β).isUnit
  have hinv_neg : (-(weightedLogisticInfo X β))⁻¹ = -(weightedLogisticInfo X β)⁻¹ :=
    Matrix.inv_eq_right_inv (by simp [Matrix.mul_nonsing_inv _ hHunit])
  rw [logisticNRStep_def, hinv_neg, Matrix.neg_mulVec, sub_neg_eq_add]

end NewtonRaphsonAndIRLS

/-! ### Logistic ridge, Liu-type shrinkage estimators, tuning, and asymptotic MSE -/

section RidgeLiuAndMSE

variable {ι κ : Type*}

/-- Logistic ridge shrinkage estimator
`(H + k • 1)⁻¹ *ᵥ (H *ᵥ βML)` where `H = weightedLogisticInfo X βML`. -/
noncomputable def logisticRidgeEstimate [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (βML : κ → ℝ) (k : ℝ) : κ → ℝ :=
  (weightedLogisticInfo X βML + k • 1)⁻¹ *ᵥ (weightedLogisticInfo X βML *ᵥ βML)

/-- Definitional expansion of `logisticRidgeEstimate`. -/
theorem logisticRidgeEstimate_def [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (βML : κ → ℝ) (k : ℝ) :
    logisticRidgeEstimate X βML k =
      (weightedLogisticInfo X βML + k • 1)⁻¹ *ᵥ (weightedLogisticInfo X βML *ᵥ βML) := by rfl

/-- Logistic Liu-type shrinkage estimator
`(H + k • 1)⁻¹ *ᵥ ((H - d • 1) *ᵥ βML)` where `H = weightedLogisticInfo X βML`. -/
noncomputable def logisticLiuEstimate [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (βML : κ → ℝ) (k d : ℝ) : κ → ℝ :=
  (weightedLogisticInfo X βML + k • 1)⁻¹ *ᵥ ((weightedLogisticInfo X βML - d • 1) *ᵥ βML)

/-- Definitional expansion of `logisticLiuEstimate`. -/
theorem logisticLiuEstimate_def [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (βML : κ → ℝ) (k d : ℝ) :
    logisticLiuEstimate X βML k d =
      (weightedLogisticInfo X βML + k • 1)⁻¹ *ᵥ
        ((weightedLogisticInfo X βML - d • 1) *ᵥ βML) := by rfl

/-- Ridge tuning parameter `(p + 1) / (βML ⬝ᵥ βML)`. -/
noncomputable def logisticRidgeParam [Fintype κ] (p : ℕ) (βML : κ → ℝ) : ℝ :=
  ((p : ℝ) + 1) / (βML ⬝ᵥ βML)

/-- Definitional expansion of `logisticRidgeParam`. -/
theorem logisticRidgeParam_def [Fintype κ] (p : ℕ) (βML : κ → ℝ) :
    logisticRidgeParam p βML = ((p : ℝ) + 1) / (βML ⬝ᵥ βML) := by rfl

/-- Strict positivity of `logisticRidgeParam p βML` whenever `βML ≠ 0`. -/
theorem logisticRidgeParam_pos [Fintype κ] (p : ℕ) {βML : κ → ℝ} (hβ : βML ≠ 0) :
    0 < logisticRidgeParam p βML := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hβ
  have hdot : 0 < βML ⬝ᵥ βML := lt_of_lt_of_le (mul_self_pos.mpr hj)
    (Finset.single_le_sum (fun i _ ↦ mul_self_nonneg (βML i)) (Finset.mem_univ j))
  rw [logisticRidgeParam_def]
  exact div_pos (by positivity) hdot

/-- Ridge-regularized Fisher information `weightedLogisticInfo X βML + k • 1` is positive
definite whenever `0 < k`, even for rank-deficient `X`. -/
theorem weightedLogisticInfo_add_smul_posDef [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (X : Matrix ι κ ℝ) (βML : κ → ℝ) {k : ℝ} (hk : 0 < k) :
    (weightedLogisticInfo X βML + k • (1 : Matrix κ κ ℝ)).PosDef := by
  have hkI : (k • (1 : Matrix κ κ ℝ)).PosDef := (Matrix.PosDef.one (R := ℝ) (n := κ)).smul hk
  rw [add_comm]
  exact hkI.add_posSemidef (weightedLogisticInfo_posSemidef X βML)

/-- At `d = 0`, the Liu-type logistic estimator reduces to the logistic ridge estimator. -/
theorem logisticLiuEstimate_zero [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (βML : κ → ℝ) (k : ℝ) :
    logisticLiuEstimate X βML k 0 = logisticRidgeEstimate X βML k := by
  rw [logisticLiuEstimate_def, logisticRidgeEstimate_def, zero_smul, sub_zero]

/-- At `k = 0`, the logistic ridge estimator recovers `βML` under full column rank. -/
theorem logisticRidgeEstimate_zero [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) (βML : κ → ℝ) :
    logisticRidgeEstimate X βML 0 = βML := by
  have hHunit : IsUnit (weightedLogisticInfo X βML).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (weightedLogisticInfo_posDef hX βML).isUnit
  rw [logisticRidgeEstimate_def, zero_smul, add_zero, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hHunit, Matrix.one_mulVec]

/-- Linear shrinkage operator `(H + k • 1)⁻¹ * (H - d • 1)` of the Liu-type logistic
estimator. -/
noncomputable def logisticLiuMatrix [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (βML : κ → ℝ) (k d : ℝ) : Matrix κ κ ℝ :=
  (weightedLogisticInfo X βML + k • 1)⁻¹ * (weightedLogisticInfo X βML - d • 1)

/-- Definitional expansion of `logisticLiuMatrix`. -/
theorem logisticLiuMatrix_def [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (βML : κ → ℝ) (k d : ℝ) :
    logisticLiuMatrix X βML k d =
      (weightedLogisticInfo X βML + k • 1)⁻¹ * (weightedLogisticInfo X βML - d • 1) := by rfl

/-- Matrix-vector factorization
`logisticLiuEstimate X βML k d = logisticLiuMatrix X βML k d *ᵥ βML`. -/
theorem logisticLiuEstimate_eq_mulVec [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (βML : κ → ℝ) (k d : ℝ) :
    logisticLiuEstimate X βML k d = logisticLiuMatrix X βML k d *ᵥ βML := by
  rw [logisticLiuEstimate_def, logisticLiuMatrix_def, Matrix.mulVec_mulVec]

/-- Asymptotic mean squared error (variance trace plus squared bias) of the Liu-type logistic
estimator. -/
noncomputable def logisticLiuAsymMSE [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (βML β : κ → ℝ) (k d : ℝ) : ℝ :=
  Matrix.trace
      (logisticLiuMatrix X βML k d * (weightedLogisticInfo X βML)⁻¹ *
        (logisticLiuMatrix X βML k d)ᵀ) +
    ((logisticLiuMatrix X βML k d *ᵥ β - β) ⬝ᵥ (logisticLiuMatrix X βML k d *ᵥ β - β))

/-- Definitional expansion of `logisticLiuAsymMSE`. -/
theorem logisticLiuAsymMSE_def [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (βML β : κ → ℝ) (k d : ℝ) :
    logisticLiuAsymMSE X βML β k d =
      Matrix.trace
          (logisticLiuMatrix X βML k d * (weightedLogisticInfo X βML)⁻¹ *
            (logisticLiuMatrix X βML k d)ᵀ) +
        ((logisticLiuMatrix X βML k d *ᵥ β - β) ⬝ᵥ
          (logisticLiuMatrix X βML k d *ᵥ β - β)) := by rfl

/-- Closed-form variance-trace plus squared-bias identity for `logisticLiuAsymMSE` when `0 < k`. -/
theorem logisticLiuAsymMSE_eq [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (X : Matrix ι κ ℝ) (βML β : κ → ℝ) {k : ℝ} (hk : 0 < k) (d : ℝ) :
    let H := weightedLogisticInfo X βML
    logisticLiuAsymMSE X βML β k d =
      Matrix.trace ((H + k • 1)⁻¹ * (H - d • 1) * H⁻¹ * (H - d • 1) * (H + k • 1)⁻¹) +
        (k + d) ^ 2 * (((H + k • 1)⁻¹ *ᵥ β) ⬝ᵥ ((H + k • 1)⁻¹ *ᵥ β)) := by
  intro H
  have hHsym : Hᵀ = H := (weightedLogisticInfo_isSymm X βML).eq
  have hHk : (H + k • (1 : Matrix κ κ ℝ)).PosDef :=
    weightedLogisticInfo_add_smul_posDef X βML hk
  have hHk_unit : IsUnit (H + k • (1 : Matrix κ κ ℝ)).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hHk.isUnit
  have hHk_sym : (H + k • (1 : Matrix κ κ ℝ))ᵀ = H + k • (1 : Matrix κ κ ℝ) := hHk.isHermitian
  have hHk_inv_sym : ((H + k • (1 : Matrix κ κ ℝ))⁻¹)ᵀ = (H + k • (1 : Matrix κ κ ℝ))⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hHk_sym]
  have hHd_sym : (H - d • (1 : Matrix κ κ ℝ))ᵀ = H - d • (1 : Matrix κ κ ℝ) := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hHsym]
  have hM_trans :
      (logisticLiuMatrix X βML k d)ᵀ =
        (H - d • (1 : Matrix κ κ ℝ)) * (H + k • (1 : Matrix κ κ ℝ))⁻¹ := by
    rw [logisticLiuMatrix_def, Matrix.transpose_mul, hHd_sym, hHk_inv_sym]
  have htrace :
      logisticLiuMatrix X βML k d * H⁻¹ * (logisticLiuMatrix X βML k d)ᵀ =
        (H + k • 1)⁻¹ * (H - d • 1) * H⁻¹ * (H - d • 1) * (H + k • 1)⁻¹ := by
    rw [hM_trans, logisticLiuMatrix_def]; simp only [Matrix.mul_assoc]; rfl
  have hM_sub_one :
      logisticLiuMatrix X βML k d - 1 = -(k + d) • (H + k • (1 : Matrix κ κ ℝ))⁻¹ := by
    have h1 : (1 : Matrix κ κ ℝ) = (H + k • (1 : Matrix κ κ ℝ))⁻¹ * (H + k • 1) :=
      (Matrix.nonsing_inv_mul _ hHk_unit).symm
    calc logisticLiuMatrix X βML k d - 1
        = (H + k • 1)⁻¹ * (H - d • 1) - (H + k • 1)⁻¹ * (H + k • 1) := by
          rw [logisticLiuMatrix_def]; conv_lhs => rhs; rw [h1]
      _ = (H + k • 1)⁻¹ * ((H - d • 1) - (H + k • 1)) := (Matrix.mul_sub _ _ _).symm
      _ = (H + k • 1)⁻¹ * (-(k + d) • (1 : Matrix κ κ ℝ)) := by
          congr 1; ext i j; simp [sub_eq_add_neg]; ring
      _ = -(k + d) • (H + k • (1 : Matrix κ κ ℝ))⁻¹ := by rw [Matrix.mul_smul, Matrix.mul_one]
  have hbias_vec :
      logisticLiuMatrix X βML k d *ᵥ β - β = -(k + d) • ((H + k • 1)⁻¹ *ᵥ β) := by
    have hmul := congrArg (· *ᵥ β) hM_sub_one
    rwa [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hmul
  have hbias :
      (logisticLiuMatrix X βML k d *ᵥ β - β) ⬝ᵥ (logisticLiuMatrix X βML k d *ᵥ β - β) =
        (k + d) ^ 2 * (((H + k • 1)⁻¹ *ᵥ β) ⬝ᵥ ((H + k • 1)⁻¹ *ᵥ β)) := by
    rw [hbias_vec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
  rw [logisticLiuAsymMSE_def, htrace, hbias]

/-- Nonnegativity of `logisticLiuAsymMSE` under full column rank. -/
theorem logisticLiuAsymMSE_nonneg [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec) (βML β : κ → ℝ) (k d : ℝ) :
    0 ≤ logisticLiuAsymMSE X βML β k d := by
  have hHinv : (weightedLogisticInfo X βML)⁻¹.PosSemidef :=
    (weightedLogisticInfo_posDef hX βML).inv.posSemidef
  have hvar_psd :
      (logisticLiuMatrix X βML k d * (weightedLogisticInfo X βML)⁻¹ *
        (logisticLiuMatrix X βML k d)ᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hHinv.mul_mul_conjTranspose_same (logisticLiuMatrix X βML k d)
  have hbias :
      0 ≤ (logisticLiuMatrix X βML k d *ᵥ β - β) ⬝ᵥ (logisticLiuMatrix X βML k d *ᵥ β - β) := by
    rw [dotProduct]; exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  rw [logisticLiuAsymMSE_def]
  exact add_nonneg hvar_psd.trace_nonneg hbias

end RidgeLiuAndMSE

/-! ### Concrete `Fin 3 × Fin 2` non-vacuity witness -/

section NonVacuityWitness

/-- Concrete full-rank `Fin 3 × Fin 2` witness satisfying `(weightedLogisticInfo X βML).PosDef`,
the IRLS-to-Newton--Raphson identity `irlsEstimate_workingResponse_eq_nrStep`, and strict
positivity `0 < logisticRidgeParam`. -/
theorem logistic_fin_three_two_witness :
    let f₁ : Fin 3 → ℝ := ![1, 1, 1]
    let f₂ : Fin 3 → ℝ := ![0, 1, 2]
    let X : Matrix (Fin 3) (Fin 2) ℝ := ProbabilityTheory.designMatrixTwo f₁ f₂
    let y : Fin 3 → ℝ := ![1, 0, 1]
    let βML : Fin 2 → ℝ := ![1, -1]
    Function.Injective X.mulVec ∧
      (weightedLogisticInfo X βML).PosDef ∧
      irlsEstimate X (irlsWorkingResponse X y βML) (logisticWeightMatrix X βML) =
        logisticNRStep X y βML ∧
      0 < logisticRidgeParam 2 βML := by
  intro f₁ f₂ X y βML
  have hX : Function.Injective X.mulVec := by
    intro u v huv
    have h0 := congrFun huv 0
    have h1 := congrFun huv 1
    simp only [X, ProbabilityTheory.designMatrixTwo_mulVec, f₁, f₂, Matrix.cons_val_zero,
      Matrix.cons_val_one, mul_zero, add_zero, mul_one] at h0 h1
    ext j
    fin_cases j
    · exact h0
    · change u 1 = v 1; linarith
  have hβ : βML ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; norm_num [βML] at h0
  exact ⟨hX, weightedLogisticInfo_posDef hX βML,
    irlsEstimate_workingResponse_eq_nrStep hX y βML, logisticRidgeParam_pos 2 hβ⟩

end NonVacuityWitness

/-! ### Zamanzade--Mahdizadeh binary-response external observer generator -/

section LogisticObserverGenerator

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

/-- Binary-response external observer mean shift `ρ / √((1 - ρ ^ 2) * (p * (1 - p)))`
from the Zamanzade--Mahdizadeh (2018) observer simulation model. -/
noncomputable def logisticObserverShift (ρ p : ℝ) : ℝ :=
  ρ / Real.sqrt ((1 - ρ ^ 2) * (p * (1 - p)))

/-- Definitional expansion of `logisticObserverShift`. -/
theorem logisticObserverShift_def (ρ p : ℝ) :
    logisticObserverShift ρ p = ρ / Real.sqrt ((1 - ρ ^ 2) * (p * (1 - p))) := by rfl

/-- Zamanzade--Mahdizadeh (2018) binary-response external observer generator
`logisticObserverShift ρ p * y ω + z ω` combining a binary response `y` with success
probability `p` and an independent unit-variance noise variable `z`. -/
noncomputable def logisticObserverGenerator {Ω : Type*} (ρ p : ℝ) (y z : Ω → ℝ) (ω : Ω) : ℝ :=
  logisticObserverShift ρ p * y ω + z ω

/-- Definitional expansion of `logisticObserverGenerator`. -/
theorem logisticObserverGenerator_def {Ω : Type*} (ρ p : ℝ) (y z : Ω → ℝ) :
    logisticObserverGenerator ρ p y z =
      fun ω ↦ logisticObserverShift ρ p * y ω + z ω := by rfl

/-- Pointwise evaluation of `logisticObserverGenerator`. -/
@[simp]
theorem logisticObserverGenerator_apply {Ω : Type*} (ρ p : ℝ) (y z : Ω → ℝ) (ω : Ω) :
    logisticObserverGenerator ρ p y z ω = logisticObserverShift ρ p * y ω + z ω := by rfl

/-- Variance `(1 - ρ ^ 2)⁻¹` of the Zamanzade--Mahdizadeh external observer generator when `y`
and `z` are independent square-integrable variables with `Var[y; P] = p * (1 - p)` and
`Var[z; P] = 1`. -/
theorem variance_logisticObserverGenerator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {y z : Ω → ℝ} (hy : MemLp y 2 P) (hz : MemLp z 2 P)
    (hind : y ⟂ᵢ[P] z) {ρ p : ℝ} (hρ : |ρ| < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hvy : Var[y; P] = p * (1 - p)) (hvz : Var[z; P] = 1) :
    Var[logisticObserverGenerator ρ p y z; P] = (1 - ρ ^ 2)⁻¹ := by
  have hρ2 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.mp hρ]
  have hpq : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have hrad : 0 < (1 - ρ ^ 2) * (p * (1 - p)) := mul_pos hρ2 hpq
  rw [show logisticObserverGenerator ρ p y z = logisticObserverShift ρ p • y + z from by
      ext ω; simp,
    variance_add (hy.const_smul _) hz, variance_smul, covariance_smul_left,
    hind.covariance_eq_zero hy hz, mul_zero, mul_zero, add_zero, hvy, hvz,
    logisticObserverShift_def, div_pow, Real.sq_sqrt hrad.le]
  field_simp [hρ2.ne', hpq.ne']
  ring

/-- Exact target Pearson correlation `ρ` achieved by `logisticObserverGenerator ρ p y z` with the
binary response `y` when `y` and `z` are independent with `Var[y; P] = p * (1 - p)` and
`Var[z; P] = 1`. -/
theorem pearsonCorr_logisticObserverGenerator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {y z : Ω → ℝ} (hy : MemLp y 2 P) (hz : MemLp z 2 P)
    (hind : y ⟂ᵢ[P] z) {ρ p : ℝ} (hρ : |ρ| < 1) (hp0 : 0 < p) (hp1 : p < 1)
    (hvy : Var[y; P] = p * (1 - p)) (hvz : Var[z; P] = 1) :
    ProbabilityTheory.pearsonCorr (logisticObserverGenerator ρ p y z) y P = ρ := by
  have hρ2 : 0 < 1 - ρ ^ 2 := by nlinarith [abs_lt.mp hρ]
  have hpq : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have hcov : cov[logisticObserverGenerator ρ p y z, y; P] =
      logisticObserverShift ρ p * (p * (1 - p)) := by
    rw [show logisticObserverGenerator ρ p y z = logisticObserverShift ρ p • y + z from by
        ext ω; simp,
      covariance_add_left (hy.const_smul _) hz hy, covariance_smul_left,
      covariance_self hy.aemeasurable, hind.symm.covariance_eq_zero hz hy, add_zero, hvy]
  rw [pearsonCorr_def, hcov, variance_logisticObserverGenerator hy hz hind hρ hp0 hp1 hvy hvz,
    hvy, logisticObserverShift_def, Real.sqrt_inv, Real.sqrt_mul hρ2.le]
  have h1 : Real.sqrt (1 - ρ ^ 2) ≠ 0 := Real.sqrt_ne_zero'.mpr hρ2
  have h2 : Real.sqrt (p * (1 - p)) ≠ 0 := Real.sqrt_ne_zero'.mpr hpq
  field_simp [h1, h2]
  rw [Real.sq_sqrt hpq.le, mul_assoc]

/-- Concrete non-vacuity witness on `(Bool × Bool, fairBoolMeasure.prod fairBoolMeasure)` with
`p = 1 / 2` and `ρ = 1 / 2`: `y ω = (rademacherBool ω.1 + 1) / 2` has variance `1 / 4`,
`z ω = rademacherBool ω.2` has variance `1`, `logisticObserverGenerator (1 / 2) (1 / 2) y z` has
variance `4 / 3`, and its Pearson correlation with `y` equals `1 / 2`. -/
theorem exists_logisticObserverGenerator_witness :
    let P : Measure (Bool × Bool) := fairBoolMeasure.prod fairBoolMeasure
    let y : Bool × Bool → ℝ := fun ω ↦ (rademacherBool ω.1 + 1) / 2
    let z : Bool × Bool → ℝ := fun ω ↦ rademacherBool ω.2
    MemLp y 2 P ∧ MemLp z 2 P ∧ y ⟂ᵢ[P] z ∧
      Var[y; P] = (1 / 2 : ℝ) * (1 - 1 / 2) ∧ Var[z; P] = 1 ∧
      Var[logisticObserverGenerator (1 / 2) (1 / 2) y z; P] = 4 / 3 ∧
      ProbabilityTheory.pearsonCorr (logisticObserverGenerator (1 / 2) (1 / 2) y z) y P =
        1 / 2 := by
  intro P y z
  have hy : MemLp y 2 P := by
    refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (.of_forall fun ω ↦ ?_)
    rcases ω with ⟨b₁, _⟩
    cases b₁ <;> norm_num [y]
  have hz : MemLp z 2 P := by
    refine MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable 1 (.of_forall fun ω ↦ ?_)
    rcases ω with ⟨_, b₂⟩
    cases b₂ <;> simp [z]
  have hind : y ⟂ᵢ[P] z :=
    indepFun_prod (Measurable.of_discrete : Measurable fun b : Bool ↦ (rademacherBool b + 1) / 2)
      (Measurable.of_discrete : Measurable rademacherBool)
  have hvy : Var[y; P] = (1 / 2 : ℝ) * (1 - 1 / 2) := by
    have hy_eq : y = fun ω ↦ ((1 / 2 : ℝ) * rademacherBool ω.1) + 1 / 2 := by
      ext ω; simp only [y]; ring
    rw [hy_eq, variance_add_const Measurable.of_discrete.aestronglyMeasurable, variance_const_mul,
      (measurePreserving_fst (μ := fairBoolMeasure) (ν := fairBoolMeasure)).variance_fun_comp
        Measurable.of_discrete.aemeasurable,
      variance_rademacherBool]
    norm_num
  have hvz : Var[z; P] = 1 := by
    rw [show z = fun ω : Bool × Bool ↦ rademacherBool ω.2 from rfl,
      (measurePreserving_snd (μ := fairBoolMeasure) (ν := fairBoolMeasure)).variance_fun_comp
        Measurable.of_discrete.aemeasurable,
      variance_rademacherBool]
  have hvar : Var[logisticObserverGenerator (1 / 2) (1 / 2) y z; P] = 4 / 3 := by
    rw [variance_logisticObserverGenerator hy hz hind (by norm_num) (by norm_num) (by norm_num)
      hvy hvz]
    norm_num
  have hcorr :
      ProbabilityTheory.pearsonCorr (logisticObserverGenerator (1 / 2) (1 / 2) y z) y P =
        1 / 2 :=
    pearsonCorr_logisticObserverGenerator hy hz hind (by norm_num) (by norm_num) (by norm_num)
      hvy hvz
  exact ⟨hy, hz, hind, hvy, hvz, hvar, hcorr⟩

end LogisticObserverGenerator

end Papers.arxiv_2110_07851
