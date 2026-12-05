module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viet Anh Nguyen, Soroosh Shafiee, Damir
   Filipović, Daniel Kuhn, "Mean-Covariance Robust Risk Measurement", arXiv:2112.09959 (v3),
   https://arxiv.org/abs/2112.09959. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Moments.Variance
public import Papers.arxiv_2112_09959.StandardRiskStability
public import Papers.arxiv_2112_09959.SupportFunctionU
public import Papers.arxiv_2112_09959.WassersteinEquivalence

import TauCeti.Analysis.Matrix.Spectrum

/-!
# Mean-Variance Risk Measures and Second-Order Cone Reformulation

Formalization of Appendix E (`sect:mean:var`, Theorem 12 `theorem:meanvar`, Proposition 15
`prop:WC:meanvar`, `arxiv.tex:2369–2465`) of Nguyen, Shafiee, Filipović, and Kuhn,
*"Mean-Covariance Robust Risk Measurement"* (`arXiv:2112.09959v3`), proved under standard Lean
axioms.

## Main declarations

- `meanVarianceRisk`, `meanVarianceRisk_def`, `meanVarianceRisk_apply`: mean-variance risk
  measure `E_Q[ℓ(ξ)] + β Var_Q(ℓ(ξ))`.
- `meanVarianceRisk_lawInvariant`, `meanVarianceRisk_isTranslationInvariant`,
  `meanVarianceRisk_not_isPosHomogeneousRisk`, `meanVarianceRisk_neg_inner`: law invariance,
  translation invariance (for integrable losses), failure of positive homogeneity (`β ≠ 0`,
  `n ≥ 1`), and explicit quadratic evaluation on linear portfolio losses `-⟪w, ξ⟫`.
- `sSup_meanVariance_linear_structuredChebyshevSet`,
  `worstCaseRisk_meanVariance_wasserstein_eq_gelbrich`,
  `worstCaseRisk_meanVariance_gelbrich_eq_supportFunU`: moment-projection reduction,
  Wasserstein–Gelbrich equivalence, and identification with `supportFunU` at
  `(-w, β • w wᵀ)`.
- `maxEigenvalue_smul_vecMulVec`, `shermanMorrison_vecMulVec_inv`: spectral and resolvent
  identities for rank-one perturbations `γ I - β w wᵀ`.
- `meanVarianceGelbrichSOCPSet`, `supportFunU_meanVariance_eq_socp`,
  `worstCaseRisk_meanVariance_gelbrich_eq_socp`,
  `worstCaseRisk_meanVariance_wasserstein_eq_socp`: **Theorem 12 (`theorem:meanvar`,
  `eq:MV:refor`)**.
- `worstCaseMoments_meanVariance_gelbrich_of_structural`,
  `worstCaseMoments_meanVariance_gelbrich_M2`,
  `exists_worstCaseDist_meanVariance_gelbrich_gaussian`: **Proposition 15 (`prop:WC:meanvar`)**
  uniqueness and attainment of extremal first and second moments.

## Source correspondence

- `sect:mean:var` (`arxiv.tex:2369–2377`): `meanVarianceRisk`,
  `meanVarianceRisk_lawInvariant`, `meanVarianceRisk_isTranslationInvariant`,
  `meanVarianceRisk_not_isPosHomogeneousRisk`.
- `theorem:meanvar` & `eq:MV:refor` (`arxiv.tex:2378–2444`): `meanVarianceGelbrichSOCPSet`,
  `worstCaseRisk_meanVariance_wasserstein_eq_gelbrich`,
  `worstCaseRisk_meanVariance_gelbrich_eq_socp`,
  `worstCaseRisk_meanVariance_wasserstein_eq_socp`.
- `prop:WC:meanvar` (`arxiv.tex:2448–2464`): `maxEigenvalue_smul_vecMulVec`,
  `worstCaseMoments_meanVariance_gelbrich_of_structural`,
  `worstCaseMoments_meanVariance_gelbrich_M2`,
  `exists_worstCaseDist_meanVariance_gelbrich_gaussian`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal InnerProductSpace MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2112_09959

/-! ### 1. Mean-Variance Risk Measures (`sect:mean:var`) -/

section MeanVarianceRiskMeasure

variable {n : ℕ}

/-- **Mean-variance risk measure (`sect:mean:var`, `arxiv.tex:2373`)**: for risk-aversion
coefficient `β`, distribution `Q`, and loss function `ℓ`, evaluates
`E_Q[ℓ(ξ)] + β * Var_Q(ℓ(ξ))`. -/
@[expose] def meanVarianceRisk (β : ℝ) (Q : Measure (EuclideanSpace ℝ (Fin n)))
    (ℓ : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  ∫ x, ℓ x ∂Q + β * ProbabilityTheory.variance ℓ Q

/-- Definitional expansion of `meanVarianceRisk`. -/
lemma meanVarianceRisk_def (β : ℝ) :
    (meanVarianceRisk β :
      Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ) =
      fun Q ℓ ↦ ∫ x, ℓ x ∂Q + β * ProbabilityTheory.variance ℓ Q :=
  rfl

/-- Pointwise evaluation of `meanVarianceRisk`. -/
@[grind =]
lemma meanVarianceRisk_apply (β : ℝ) (Q : Measure (EuclideanSpace ℝ (Fin n)))
    (ℓ : EuclideanSpace ℝ (Fin n) → ℝ) :
    meanVarianceRisk β Q ℓ = ∫ x, ℓ x ∂Q + β * ProbabilityTheory.variance ℓ Q :=
  rfl

/-- `meanVarianceRisk β` forms a law-invariant family of risk measures on any set of Borel
probability measures `M_set`. -/
theorem meanVarianceRisk_lawInvariant (β : ℝ)
    (M_set : Set (Measure (EuclideanSpace ℝ (Fin n)))) :
    IsLawInvariantFamily M_set (meanVarianceRisk β) := by
  intro Q₁ _ Q₂ _ ℓ₁ ℓ₂ hm₁ hm₂ hmap
  have hint : ∫ x, ℓ₁ x ∂Q₁ = ∫ x, ℓ₂ x ∂Q₂ := by
    calc ∫ x, ℓ₁ x ∂Q₁ = ∫ y : ℝ, id y ∂(Q₁.map ℓ₁) :=
          (integral_map hm₁.aemeasurable continuous_id.aestronglyMeasurable).symm
      _ = ∫ y : ℝ, id y ∂(Q₂.map ℓ₂) := by rw [hmap]
      _ = ∫ x, ℓ₂ x ∂Q₂ :=
          integral_map hm₂.aemeasurable continuous_id.aestronglyMeasurable
  have hvar : ProbabilityTheory.variance ℓ₁ Q₁ = ProbabilityTheory.variance ℓ₂ Q₂ := by
    rw [← ProbabilityTheory.variance_id_map hm₁.aemeasurable, hmap,
      ProbabilityTheory.variance_id_map hm₂.aemeasurable]
  simp only [meanVarianceRisk_apply, hint, hvar]

/-- For every probability measure `Q` and `Q`-integrable loss `ℓ` (in particular for `ℓ ∈ L^2(Q)`),
`meanVarianceRisk β Q` is translation invariant. -/
theorem meanVarianceRisk_isTranslationInvariant (β : ℝ)
    {Q : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure Q]
    {ℓ : EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : Integrable ℓ Q) (c : ℝ) :
    meanVarianceRisk β Q (fun x ↦ ℓ x + c) = meanVarianceRisk β Q ℓ + c := by
  have hint : ∫ x, (ℓ x + c) ∂Q = (∫ x, ℓ x ∂Q) + c := by
    rw [integral_add hℓ (integrable_const c), integral_const, probReal_univ, one_smul]
  have hvar : ProbabilityTheory.variance (fun x ↦ ℓ x + c) Q = ProbabilityTheory.variance ℓ Q :=
    ProbabilityTheory.variance_add_const hℓ.aestronglyMeasurable c
  simp only [meanVarianceRisk_apply, hint, hvar]
  ring

/-- Translation invariance of `meanVarianceRisk β Q` specialized to square-integrable losses
`MemLp ℓ 2 Q`. -/
theorem meanVarianceRisk_isTranslationInvariant_of_memLp (β : ℝ)
    {Q : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure Q]
    {ℓ : EuclideanSpace ℝ (Fin n) → ℝ} (hℓ : MemLp ℓ 2 Q) (c : ℝ) :
    meanVarianceRisk β Q (fun x ↦ ℓ x + c) = meanVarianceRisk β Q ℓ + c :=
  meanVarianceRisk_isTranslationInvariant β (hℓ.integrable one_le_two) c

/-- Evaluation of `meanVarianceRisk β Q` on the linear portfolio loss `ξ ↦ -⟪w, ξ⟫` when
`Q ∈ M2 n`: it depends on `Q` solely through the mean `∫ x, x ∂Q` and covariance
`TauCeti.covMatrix Q`. -/
theorem meanVarianceRisk_neg_inner (β : ℝ) {Q : Measure (EuclideanSpace ℝ (Fin n))}
    (hQ : Q ∈ M2 n) (w : EuclideanSpace ℝ (Fin n)) :
    meanVarianceRisk β Q (fun ξ ↦ -⟪w, ξ⟫) =
      -⟪∫ x, x ∂Q, w⟫ + β * ⟪w, (TauCeti.covMatrix Q).toEuclideanLin w⟫ := by
  have _ : IsProbabilityMeasure Q := hQ.1
  have hint : ∫ ξ, -⟪w, ξ⟫ ∂Q = -⟪∫ x, x ∂Q, w⟫ := by
    rw [integral_neg, integral_inner_eq_of_mem_M2 hQ w, real_inner_comm]
  have hmem : MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ⟪w, ξ⟫) 2 Q :=
    (innerSL ℝ w).comp_memLp' hQ.2
  have hvar : ProbabilityTheory.variance (fun ξ ↦ -⟪w, ξ⟫) Q =
      ⟪w, (TauCeti.covMatrix Q).toEuclideanLin w⟫ := by
    rw [ProbabilityTheory.variance_fun_neg,
      ProbabilityTheory.variance_eq_integral hmem.aemeasurable,
      integral_inner_eq_of_mem_M2 hQ w]
    have hfn : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ (⟪w, ξ⟫ - ⟪w, ∫ y, y ∂Q⟫) ^ 2) =
        fun ξ ↦ ⟪w, ξ - ∫ y, y ∂Q⟫ ^ 2 := by
      ext ξ; rw [inner_sub_right]
    rw [hfn, integral_inner_sub_sq_eq_of_mem_M2 hQ w]
  rw [meanVarianceRisk_apply, hint, hvar]

/-- For `n ≥ 1` and `β ≠ 0`, `meanVarianceRisk β` fails to be positively homogeneous
(`arxiv.tex:2376`), witnessed by the standard Gaussian distribution `N(0, I)`. -/
theorem meanVarianceRisk_not_isPosHomogeneousRisk [NeZero n] {β : ℝ} (hβ : β ≠ 0) :
    ¬ IsPosHomogeneousRisk (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1)
      (meanVarianceRisk β (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1)) := by
  intro hph
  let Q := multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1
  have hQM2 : Q ∈ M2 n :=
    (isStableAmbiguitySet_gaussianAmbiguitySet n).subset_M2 ⟨0, 1, Matrix.PosSemidef.one, rfl⟩
  let e₀ : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single ⟨0, NeZero.pos n⟩ (1 : ℝ))
  let ℓ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ -⟪e₀, x⟫
  have hev1 : meanVarianceRisk β Q ℓ = β := by
    rw [meanVarianceRisk_neg_inner β hQM2 e₀, ProbabilityTheory.integral_id_multivariateGaussian,
      TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one,
      inner_zero_left, neg_zero, zero_add, Matrix.toLpLin_one, LinearMap.id_apply,
      real_inner_self_eq_norm_sq]
    have hnorm : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [e₀, Pi.single_apply]
    rw [hnorm, mul_one]
  have hev2 : meanVarianceRisk β Q (fun x ↦ 2 * ℓ x) = 4 * β := by
    have hfn : (fun x : EuclideanSpace ℝ (Fin n) ↦ 2 * ℓ x) = fun x ↦ -⟪(2 : ℝ) • e₀, x⟫ := by
      ext x; simp only [ℓ, inner_smul_left, conj_trivial]; ring
    rw [hfn, meanVarianceRisk_neg_inner β hQM2 ((2 : ℝ) • e₀),
      ProbabilityTheory.integral_id_multivariateGaussian,
      TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one,
      inner_zero_left, neg_zero, zero_add, Matrix.toLpLin_one, LinearMap.id_apply,
      inner_smul_left, inner_smul_right, conj_trivial, real_inner_self_eq_norm_sq]
    have hnorm : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [e₀, Pi.single_apply]
    rw [hnorm]; ring
  have hℓ_lp : MemLp ℓ 2 Q := ((innerSL ℝ e₀).comp_memLp' hQM2.2).neg
  have h2 := hph ℓ hℓ_lp 2 (by norm_num)
  rw [hev1, hev2] at h2
  exact hβ (by linarith)

end MeanVarianceRiskMeasure

/-! ### 2. Chebyshev Evaluation, Wasserstein–Gelbrich Equivalence, and `supportFunU` -/

section ChebyshevAndEquivalence

variable {n : ℕ}

/-- Every distribution `Q ∈ structuredChebyshevSet S μ S₀` (`S ⊆ M2 n`) has the exact same
mean-variance risk `-⟪μ, w⟫ + β * ⟪w, S₀ w⟫` for linear losses `-⟪w, ξ⟫`. -/
lemma meanVarianceRisk_neg_inner_eq_of_mem_structuredChebyshevSet
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hS : S ⊆ M2 n)
    {μ : EuclideanSpace ℝ (Fin n)} {S₀ : Matrix (Fin n) (Fin n) ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin n))} (hQ : Q ∈ structuredChebyshevSet S μ S₀)
    (β : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    meanVarianceRisk β Q (fun ξ ↦ -⟪w, ξ⟫) = -⟪μ, w⟫ + β * ⟪w, S₀.toEuclideanLin w⟫ := by
  rw [meanVarianceRisk_neg_inner β (hS hQ.1) w, hQ.2.1, hQ.2.2]

/-- The worst-case mean-variance risk over any nonempty structured Chebyshev ambiguity set
`structuredChebyshevSet S μ S₀` (`S ⊆ M2 n`) depends only on `(μ, S₀)` and equals
`-⟪μ, w⟫ + β * ⟪w, S₀ w⟫`. -/
theorem sSup_meanVariance_linear_structuredChebyshevSet
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hS : S ⊆ M2 n)
    {μ : EuclideanSpace ℝ (Fin n)} {S₀ : Matrix (Fin n) (Fin n) ℝ}
    (hne : (structuredChebyshevSet S μ S₀).Nonempty)
    (β : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    sSup ((fun Q ↦ meanVarianceRisk β Q (fun ξ ↦ -⟪w, ξ⟫)) ''
        structuredChebyshevSet S μ S₀) =
      -⟪μ, w⟫ + β * ⟪w, S₀.toEuclideanLin w⟫ := by
  obtain ⟨Q₀, hQ₀⟩ := hne
  have himg : ((fun Q ↦ meanVarianceRisk β Q (fun ξ ↦ -⟪w, ξ⟫)) ''
      structuredChebyshevSet S μ S₀) = {-⟪μ, w⟫ + β * ⟪w, S₀.toEuclideanLin w⟫} := by
    ext val
    simp only [mem_image, mem_singleton_iff]
    exact ⟨fun ⟨Q, hQ, hval⟩ ↦
        hval ▸ meanVarianceRisk_neg_inner_eq_of_mem_structuredChebyshevSet hS hQ β w,
      fun hval ↦ ⟨Q₀, hQ₀,
        hval ▸ meanVarianceRisk_neg_inner_eq_of_mem_structuredChebyshevSet hS hQ₀ β w⟩⟩
  rw [himg, csSup_singleton]

/-- Realizability of arbitrary moment pairs `(μ, S₀)` (`S₀ ⪰ 0`) in `M2 n` via
`multivariateGaussian μ S₀`. -/
lemma nonempty_structuredChebyshevSet_M2 (μ : EuclideanSpace ℝ (Fin n))
    {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef) :
    (structuredChebyshevSet (M2 n) μ S₀).Nonempty := by
  refine ⟨multivariateGaussian μ S₀, ?_,
    ProbabilityTheory.integral_id_multivariateGaussian,
    TauCeti.Probability.covMatrix_multivariateGaussian μ hS₀⟩
  exact (isStableAmbiguitySet_gaussianAmbiguitySet n).subset_M2 ⟨μ, S₀, hS₀, rfl⟩

/-- Realizability of arbitrary moment pairs `(μ, S₀)` (`S₀ ⪰ 0`) in `gaussianAmbiguitySet n`. -/
lemma nonempty_structuredChebyshevSet_gaussian (μ : EuclideanSpace ℝ (Fin n))
    {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef) :
    (structuredChebyshevSet (gaussianAmbiguitySet n) μ S₀).Nonempty :=
  ⟨multivariateGaussian μ S₀, ⟨μ, S₀, hS₀, rfl⟩,
    ProbabilityTheory.integral_id_multivariateGaussian,
    TauCeti.Probability.covMatrix_multivariateGaussian μ hS₀⟩

/-- Realizability of arbitrary moment pairs `(μ, S₀)` (`S₀ ⪰ 0`) in any structural ambiguity set
`S` containing a nominal distribution `P_hat` with positive definite covariance. -/
lemma nonempty_structuredChebyshevSet_of_isStructural_posDef
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hS : IsStructuralAmbiguitySet S)
    {P_hat : Measure (EuclideanSpace ℝ (Fin n))} (hP : P_hat ∈ S)
    (hSHat : (TauCeti.covMatrix P_hat).PosDef)
    (μ : EuclideanSpace ℝ (Fin n)) {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef) :
    (structuredChebyshevSet S μ S₀).Nonempty := by
  let A := optimalTransportMatrix (TauCeti.covMatrix P_hat) S₀
  let b := μ - A.toEuclideanLin (∫ x, x ∂P_hat)
  have hA := posSemidef_optimalTransportMatrix hSHat S₀
  refine ⟨P_hat.map (fun x ↦ A.toEuclideanLin x + b),
    hS.map_affine_of_posSemidef hP hA b, ?_, ?_⟩
  · rw [integral_id_map_affine_of_mem_M2 (hS.mem_M2 hP) A b]; dsimp [b]; abel
  · rw [covMatrix_map_affine_of_mem_M2 (hS.mem_M2 hP) A b]
    exact optimalTransportMatrix_mul_eq hSHat hS₀

/-- Realizability of arbitrary moment pairs `(μ, S₀)` (`S₀ ⪰ 0`) in
`generatedPreStructuralSet P_hat` when `P_hat ∈ M2 n` has positive definite covariance. -/
lemma nonempty_structuredChebyshevSet_generatedPreStructuralSet
    {P_hat : Measure (EuclideanSpace ℝ (Fin n))} (hP : P_hat ∈ M2 n)
    (hSHat : (TauCeti.covMatrix P_hat).PosDef)
    (μ : EuclideanSpace ℝ (Fin n)) {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef) :
    (structuredChebyshevSet (generatedPreStructuralSet P_hat) μ S₀).Nonempty := by
  let A := optimalTransportMatrix (TauCeti.covMatrix P_hat) S₀
  let b := μ - A.toEuclideanLin (∫ x, x ∂P_hat)
  have hA := posSemidef_optimalTransportMatrix hSHat S₀
  refine ⟨P_hat.map (fun x ↦ A.toEuclideanLin x + b), ⟨A, b, hA, rfl⟩, ?_, ?_⟩
  · rw [integral_id_map_affine_of_mem_M2 hP A b]; dsimp [b]; abel
  · rw [covMatrix_map_affine_of_mem_M2 hP A b]
    exact optimalTransportMatrix_mul_eq hSHat hS₀

/-- **Wasserstein–Gelbrich equivalence for mean-variance risk (`theorem:meanvar`, first part)**:
for any structural ambiguity set `S` containing `P_hat` with `(TauCeti.covMatrix P_hat).PosDef`,
the worst-case mean-variance risk of `-⟪w, ξ⟫` over `wassersteinAmbiguitySet S ρ P_hat` equals
the worst-case mean-variance risk over `gelbrichAmbiguitySet S ρ μHat SHat` (by Proposition 1,
`image_moments_wassersteinAmbiguitySet_eq_of_posDef`). -/
theorem worstCaseRisk_meanVariance_wasserstein_eq_gelbrich
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hS : IsStructuralAmbiguitySet S)
    {P_hat : Measure (EuclideanSpace ℝ (Fin n))} (hP : P_hat ∈ S)
    (hSHat : (TauCeti.covMatrix P_hat).PosDef) (ρ β : ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    sSup ((fun Q ↦ meanVarianceRisk β Q (fun ξ ↦ -⟪w, ξ⟫)) ''
        wassersteinAmbiguitySet S ρ P_hat) =
      sSup ((fun Q ↦ meanVarianceRisk β Q (fun ξ ↦ -⟪w, ξ⟫)) ''
        gelbrichAmbiguitySet S ρ (∫ x, x ∂P_hat) (TauCeti.covMatrix P_hat)) := by
  let μHat := ∫ x, x ∂P_hat
  let SHat := TauCeti.covMatrix P_hat
  let mom : Measure (EuclideanSpace ℝ (Fin n)) →
      EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ :=
    fun Q ↦ (∫ x, x ∂Q, TauCeti.covMatrix Q)
  let φ : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ → ℝ :=
    fun p ↦ -⟪p.1, w⟫ + β * ⟪w, p.2.toEuclideanLin w⟫
  have himg_W : ((fun Q ↦ meanVarianceRisk β Q (fun ξ ↦ -⟪w, ξ⟫)) ''
      wassersteinAmbiguitySet S ρ P_hat) = φ '' (mom '' wassersteinAmbiguitySet S ρ P_hat) := by
    ext y; simp only [mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      exact ⟨Q, hQ, (meanVarianceRisk_neg_inner β (hS.mem_M2 hQ.1) w).symm⟩
    · rintro ⟨Q, hQ, rfl⟩
      exact ⟨Q, hQ, meanVarianceRisk_neg_inner β (hS.mem_M2 hQ.1) w⟩
  have hmom_W : mom '' wassersteinAmbiguitySet S ρ P_hat = meanCovBall ρ μHat SHat :=
    image_moments_wassersteinAmbiguitySet_eq_of_posDef hS hP ρ hSHat
  have hmom_G : mom '' gelbrichAmbiguitySet S ρ μHat SHat = meanCovBall ρ μHat SHat := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨Q, hQ, rfl⟩; exact hQ.2
    · rw [← hmom_W]
      exact image_mono (wassersteinAmbiguitySet_subset_gelbrichAmbiguitySet hS.subset_M2 hP ρ)
  have himg_G : ((fun Q ↦ meanVarianceRisk β Q (fun ξ ↦ -⟪w, ξ⟫)) ''
      gelbrichAmbiguitySet S ρ μHat SHat) = φ '' (mom '' gelbrichAmbiguitySet S ρ μHat SHat) := by
    ext y; simp only [mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨Q, hQ, rfl⟩
      exact ⟨Q, hQ, (meanVarianceRisk_neg_inner β (hS.mem_M2 hQ.1) w).symm⟩
    · rintro ⟨Q, hQ, rfl⟩
      exact ⟨Q, hQ, meanVarianceRisk_neg_inner β (hS.mem_M2 hQ.1) w⟩
  rw [himg_W, hmom_W, himg_G, hmom_G]

/-- Symmetry of the rank-one outer product `w wᵀ`. -/
lemma isSymm_vecMulVec (w : EuclideanSpace ℝ (Fin n)) :
    (Matrix.vecMulVec w.ofLp w.ofLp).IsSymm := by
  ext i j; simp [Matrix.vecMulVec_apply, mul_comm]

/-- Symmetry of the scaled rank-one outer product `β • w wᵀ`. -/
lemma isSymm_smul_vecMulVec (β : ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    (β • Matrix.vecMulVec w.ofLp w.ofLp).IsSymm :=
  (isSymm_vecMulVec w).smul β

/-- Action of `w wᵀ` on `x` equals `⟪w, x⟫ • w`. -/
lemma toEuclideanLin_vecMulVec (w x : EuclideanSpace ℝ (Fin n)) :
    (Matrix.vecMulVec w.ofLp w.ofLp).toEuclideanLin x = ⟪w, x⟫ • w := by
  ext i
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply,
    PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Trace identity `Tr((β • w wᵀ) * S₀) = β * ⟪w, S₀ w⟫` for symmetric `S₀`. -/
lemma trace_smul_vecMulVec_mul (β : ℝ) (w : EuclideanSpace ℝ (Fin n))
    {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.IsSymm) :
    Matrix.trace ((β • Matrix.vecMulVec w.ofLp w.ofLp) * S₀) = β * ⟪w, S₀.toEuclideanLin w⟫ := by
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm]
  have hvec : Matrix.vecMulVec w.ofLp w.ofLp = Matrix.of (fun i j ↦ w i * w j) := by
    ext i j; simp [Matrix.vecMulVec_apply]
  rw [hvec, trace_mul_outer hS₀ w]

/-- Reduction of the Gelbrich mean-variance risk over `gelbrichAmbiguitySet S ρ μHat SHat` to the
support function `supportFunU ρ μHat SHat (-w) (β • w wᵀ)` whenever `S ⊆ M2 n` realizes every
moment pair in `meanCovBall ρ μHat SHat`. -/
theorem worstCaseRisk_meanVariance_gelbrich_eq_supportFunU
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hS : S ⊆ M2 n)
    (ρ β : ℝ) (μHat : EuclideanSpace ℝ (Fin n)) (SHat : Matrix (Fin n) (Fin n) ℝ)
    (hreal : ∀ p ∈ meanCovBall ρ μHat SHat, (structuredChebyshevSet S p.1 p.2).Nonempty)
    (w : EuclideanSpace ℝ (Fin n)) :
    sSup ((fun Q ↦ meanVarianceRisk β Q (fun ξ ↦ -⟪w, ξ⟫)) ''
        gelbrichAmbiguitySet S ρ μHat SHat) =
      supportFunU ρ μHat SHat (-w) (β • Matrix.vecMulVec w.ofLp w.ofLp) := by
  have heval : ∀ (μ : EuclideanSpace ℝ (Fin n)) {S₀ : Matrix (Fin n) (Fin n) ℝ},
      S₀.PosSemidef →
      -⟪μ, w⟫ + β * ⟪w, S₀.toEuclideanLin w⟫ =
        ⟪-w, μ⟫ + Matrix.trace ((β • Matrix.vecMulVec w.ofLp w.ofLp) * S₀) := by
    intro μ S₀ hS₀
    rw [inner_neg_left, real_inner_comm w μ, trace_smul_vecMulVec_mul β w hS₀.isHermitian.isSymm]
  have himg : ((fun Q ↦ meanVarianceRisk β Q (fun ξ ↦ -⟪w, ξ⟫)) ''
      gelbrichAmbiguitySet S ρ μHat SHat) =
      ((fun p : EuclideanSpace ℝ (Fin n) × Matrix (Fin n) (Fin n) ℝ ↦
        ⟪-w, p.1⟫ + Matrix.trace ((β • Matrix.vecMulVec w.ofLp w.ofLp) * p.2)) ''
        meanCovBall ρ μHat SHat) := by
    ext val
    simp only [mem_image, mem_gelbrichAmbiguitySet_iff]
    constructor
    · rintro ⟨Q, ⟨hQS, hmem⟩, rfl⟩
      refine ⟨(∫ x, x ∂Q, TauCeti.covMatrix Q), hmem, ?_⟩
      rw [meanVarianceRisk_neg_inner β (hS hQS) w, heval _ hmem.1]
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨Q, hQ⟩ := hreal p hp
      refine ⟨Q, ⟨hQ.1, by rwa [hQ.2.1, hQ.2.2]⟩, ?_⟩
      rw [meanVarianceRisk_neg_inner_eq_of_mem_structuredChebyshevSet hS hQ β w, heval _ hp.1]
  rw [supportFunU_def, himg]

/-- Specialization of `worstCaseRisk_meanVariance_gelbrich_eq_supportFunU` to `S = M2 n`. -/
theorem worstCaseRisk_meanVariance_gelbrich_eq_supportFunU_M2
    (ρ β : ℝ) (μHat : EuclideanSpace ℝ (Fin n)) (SHat : Matrix (Fin n) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    sSup ((fun Q ↦ meanVarianceRisk β Q (fun ξ ↦ -⟪w, ξ⟫)) ''
        gelbrichAmbiguitySet (M2 n) ρ μHat SHat) =
      supportFunU ρ μHat SHat (-w) (β • Matrix.vecMulVec w.ofLp w.ofLp) :=
  worstCaseRisk_meanVariance_gelbrich_eq_supportFunU Subset.rfl ρ β μHat SHat
    (fun p hp ↦ nonempty_structuredChebyshevSet_M2 p.1 hp.1) w

/-- Specialization of `worstCaseRisk_meanVariance_gelbrich_eq_supportFunU` to
`gaussianAmbiguitySet n`. -/
theorem worstCaseRisk_meanVariance_gelbrich_eq_supportFunU_gaussian
    (ρ β : ℝ) (μHat : EuclideanSpace ℝ (Fin n)) (SHat : Matrix (Fin n) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    sSup ((fun Q ↦ meanVarianceRisk β Q (fun ξ ↦ -⟪w, ξ⟫)) ''
        gelbrichAmbiguitySet (gaussianAmbiguitySet n) ρ μHat SHat) =
      supportFunU ρ μHat SHat (-w) (β • Matrix.vecMulVec w.ofLp w.ofLp) :=
  worstCaseRisk_meanVariance_gelbrich_eq_supportFunU
    (isStableAmbiguitySet_gaussianAmbiguitySet n).subset_M2 ρ β μHat SHat
    (fun p hp ↦ nonempty_structuredChebyshevSet_gaussian p.1 hp.1) w

/-- Specialization of `worstCaseRisk_meanVariance_gelbrich_eq_supportFunU` to any structural
ambiguity set `S` containing a nominal distribution `P_hat` with positive definite covariance. -/
theorem worstCaseRisk_meanVariance_gelbrich_eq_supportFunU_of_structural
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hS : IsStructuralAmbiguitySet S)
    {P_hat : Measure (EuclideanSpace ℝ (Fin n))} (hP : P_hat ∈ S)
    (hSHat : (TauCeti.covMatrix P_hat).PosDef)
    (ρ β : ℝ) (μHat : EuclideanSpace ℝ (Fin n)) (SHat : Matrix (Fin n) (Fin n) ℝ)
    (w : EuclideanSpace ℝ (Fin n)) :
    sSup ((fun Q ↦ meanVarianceRisk β Q (fun ξ ↦ -⟪w, ξ⟫)) ''
        gelbrichAmbiguitySet S ρ μHat SHat) =
      supportFunU ρ μHat SHat (-w) (β • Matrix.vecMulVec w.ofLp w.ofLp) :=
  worstCaseRisk_meanVariance_gelbrich_eq_supportFunU hS.subset_M2 ρ β μHat SHat
    (fun p hp ↦ nonempty_structuredChebyshevSet_of_isStructural_posDef hS hP hSHat p.1 hp.1) w

end ChebyshevAndEquivalence

/-! ### 3. Spectrum and Sherman–Morrison Resolvent of `β • w wᵀ` -/

section RankOneResolvent

variable {n : ℕ}

/-- **Largest eigenvalue of `β • w wᵀ`**: for `0 ≤ β`, the largest eigenvalue of
`β • Matrix.vecMulVec w.ofLp w.ofLp` equals `β * ‖w‖ ^ 2`. -/
theorem maxEigenvalue_smul_vecMulVec [NeZero n] {β : ℝ} (hβ : 0 ≤ β)
    (w : EuclideanSpace ℝ (Fin n))
    (hQh : (β • Matrix.vecMulVec w.ofLp w.ofLp).IsHermitian :=
      Matrix.isHermitian_iff_isSymm.mpr (isSymm_smul_vecMulVec β w)) :
    hQh.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = β * ‖w‖ ^ 2 := by
  let Q := β • Matrix.vecMulVec w.ofLp w.ofLp
  have hmax_eq : hQh.eigenvalues₀ ⟨0, Fintype.card_pos⟩ = hQh.maxEigenvalue :=
    (Matrix.IsHermitian.maxEigenvalue_def hQh).symm
  rw [hmax_eq]
  have hquad : ∀ x : EuclideanSpace ℝ (Fin n), ⟪x, Q.toEuclideanLin x⟫ = β * ⟪w, x⟫ ^ 2 := by
    intro x
    have hsmul : Q.toEuclideanLin x =
        β • (Matrix.vecMulVec w.ofLp w.ofLp).toEuclideanLin x := by
      ext i
      simp [Q, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [hsmul, toEuclideanLin_vecMulVec, inner_smul_right, inner_smul_right, real_inner_comm x w,
      sq]
  refine le_antisymm ?_ ?_
  · rw [Matrix.IsHermitian.maxEigenvalue_eq_sSup_range]
    refine csSup_le (Set.range_nonempty _) ?_
    rintro _ ⟨i, rfl⟩
    let u := hQh.eigenvectorBasis i
    have hnorm : ‖u‖ = 1 := hQh.eigenvectorBasis.norm_eq_one i
    have heig : Q.toEuclideanLin u = hQh.eigenvalues i • u := by
      simpa only [RCLike.ofReal_real_eq_id, id_eq] using
        Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis (hB := hQh) i
    have huq : ⟪u, Q.toEuclideanLin u⟫ = hQh.eigenvalues i := by
      rw [heig, inner_smul_right, real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one]
    have hcs : ⟪w, u⟫ ^ 2 ≤ ‖w‖ ^ 2 := by
      have h1 : |⟪w, u⟫| ≤ ‖w‖ := by simpa [hnorm] using abs_real_inner_le_norm w u
      nlinarith [sq_abs ⟪w, u⟫, abs_nonneg ⟪w, u⟫]
    rw [← huq, hquad u]
    exact mul_le_mul_of_nonneg_left hcs hβ
  · by_cases hw : w = 0
    · subst hw
      let i₀ : Fin n := ⟨0, NeZero.pos n⟩
      have h0 := hquad (hQh.eigenvectorBasis i₀)
      have heig : Q.toEuclideanLin (hQh.eigenvectorBasis i₀) =
          hQh.eigenvalues i₀ • hQh.eigenvectorBasis i₀ := by
        simpa only [RCLike.ofReal_real_eq_id, id_eq] using
          Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis (hB := hQh) i₀
      rw [heig, inner_smul_right, real_inner_self_eq_norm_sq, hQh.eigenvectorBasis.norm_eq_one i₀,
        one_pow, mul_one, inner_zero_left, zero_pow two_ne_zero, mul_zero] at h0
      have hle := Matrix.IsHermitian.eigenvalues_le_maxEigenvalue hQh i₀
      rw [norm_zero, zero_pow two_ne_zero, mul_zero]
      linarith
    · have hw_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
      have hrm := Matrix.IsHermitian.re_inner_le_maxEigenvalue_mul_norm_sq hQh w
      rw [RCLike.re_to_real, hquad w, real_inner_self_eq_norm_sq] at hrm
      nlinarith

/-- Rank-one multiplication identity `(w wᵀ) * (w wᵀ) = ‖w‖ ^ 2 • (w wᵀ)`. -/
lemma vecMulVec_mul_vecMulVec (w : EuclideanSpace ℝ (Fin n)) :
    Matrix.vecMulVec w.ofLp w.ofLp * Matrix.vecMulVec w.ofLp w.ofLp =
      ‖w‖ ^ 2 • Matrix.vecMulVec w.ofLp w.ofLp := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul]
  have hw2 : ∑ k, w.ofLp k ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs]
  calc ∑ k, w.ofLp i * w.ofLp k * (w.ofLp k * w.ofLp j)
      = (∑ k, w.ofLp k ^ 2) * (w.ofLp i * w.ofLp j) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
    _ = ‖w‖ ^ 2 * (w.ofLp i * w.ofLp j) := by rw [hw2]

/-- **Sherman–Morrison right inverse identity** for `γ • 1 - β • w wᵀ`. -/
lemma shermanMorrison_vecMulVec_mul (w : EuclideanSpace ℝ (Fin n)) {β γ : ℝ}
    (hγ : γ ≠ 0) (hden : γ - β * ‖w‖ ^ 2 ≠ 0) :
    (γ • (1 : Matrix (Fin n) (Fin n) ℝ) - β • Matrix.vecMulVec w.ofLp w.ofLp) *
      ((1 / γ) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (β / (γ * (γ - β * ‖w‖ ^ 2))) • Matrix.vecMulVec w.ofLp w.ofLp) = 1 := by
  set W := Matrix.vecMulVec w.ofLp w.ofLp
  set a : ℝ := 1 / γ
  set b : ℝ := β / (γ * (γ - β * ‖w‖ ^ 2))
  have h1 : γ * a = 1 := by dsimp [a]; field_simp
  have h2 : γ * b - β * a - β * b * ‖w‖ ^ 2 = 0 := by dsimp [a, b]; field_simp; ring
  calc (γ • (1 : Matrix (Fin n) (Fin n) ℝ) - β • W) *
        (a • (1 : Matrix (Fin n) (Fin n) ℝ) + b • W)
      = (γ * a) • (1 : Matrix (Fin n) (Fin n) ℝ) +
          (γ * b - β * a - β * b * ‖w‖ ^ 2) • W := by
          rw [sub_mul, mul_add, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, vecMulVec_mul_vecMulVec, smul_smul,
            smul_smul, smul_smul, smul_smul, smul_smul]
          ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
          ring
    _ = 1 := by rw [h1, h2, one_smul, zero_smul, add_zero]

/-- **Sherman–Morrison formula** for `(γ • 1 - β • w wᵀ)⁻¹`. -/
lemma shermanMorrison_vecMulVec_inv (w : EuclideanSpace ℝ (Fin n)) {β γ : ℝ}
    (hγ : γ ≠ 0) (hden : γ - β * ‖w‖ ^ 2 ≠ 0) :
    (γ • (1 : Matrix (Fin n) (Fin n) ℝ) - β • Matrix.vecMulVec w.ofLp w.ofLp)⁻¹ =
      (1 / γ) • (1 : Matrix (Fin n) (Fin n) ℝ) +
        (β / (γ * (γ - β * ‖w‖ ^ 2))) • Matrix.vecMulVec w.ofLp w.ofLp :=
  Matrix.inv_eq_right_inv (shermanMorrison_vecMulVec_mul w hγ hden)

/-- Trace reduction `γ² Tr((γ • 1 - β w wᵀ)⁻¹ SHat) - γ Tr(SHat) =
(γ β / (γ - β ‖w‖²)) ⟪w, SHat w⟫`. -/
lemma trace_resolvent_smul_vecMulVec_mul (SHat : Matrix (Fin n) (Fin n) ℝ) (hSHat : SHat.IsSymm)
    (w : EuclideanSpace ℝ (Fin n)) {β γ : ℝ} (hγ : γ ≠ 0) (hden : γ - β * ‖w‖ ^ 2 ≠ 0) :
    γ ^ 2 * Matrix.trace ((γ • (1 : Matrix (Fin n) (Fin n) ℝ) -
        β • Matrix.vecMulVec w.ofLp w.ofLp)⁻¹ * SHat) - γ * SHat.trace =
      (γ * β / (γ - β * ‖w‖ ^ 2)) * ⟪w, SHat.toEuclideanLin w⟫ := by
  rw [shermanMorrison_vecMulVec_inv w hγ hden, add_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul,
    trace_smul_vecMulVec_mul (β / (γ * (γ - β * ‖w‖ ^ 2))) w hSHat]
  have h1 : γ ^ 2 * ((1 / γ) * SHat.trace) = γ * SHat.trace := by field_simp
  have h2 : γ ^ 2 * (β / (γ * (γ - β * ‖w‖ ^ 2)) * ⟪w, SHat.toEuclideanLin w⟫) =
      (γ * β / (γ - β * ‖w‖ ^ 2)) * ⟪w, SHat.toEuclideanLin w⟫ := by field_simp
  rw [mul_add, h1, h2]; ring

end RankOneResolvent

/-! ### 4. Second-Order Cone Reformulation (Theorem 12, `theorem:meanvar`, `eq:MV:refor`) -/

section MeanVarianceSOCP

variable {n : ℕ}

/-- Feasible objective values of the second-order cone program `eq:MV:refor` in Theorem 12
(`theorem:meanvar`, `arxiv.tex:2382–2389`). -/
@[expose] def meanVarianceGelbrichSOCPSet (ρ β : ℝ) (μHat : EuclideanSpace ℝ (Fin n))
    (SHat : Matrix (Fin n) (Fin n) ℝ) (w : EuclideanSpace ℝ (Fin n)) : Set ℝ :=
  {val : ℝ | ∃ γ y z : ℝ,
    0 ≤ γ ∧ 0 ≤ y ∧ 0 ≤ z ∧ β * y ≤ 1 ∧
      Real.sqrt (‖(2 : ℝ) • (CFC.sqrt SHat).toEuclideanLin w‖ ^ 2 + (z + β * y - 1) ^ 2) ≤
        z - β * y + 1 ∧
      Real.sqrt (‖(2 : ℝ) • w‖ ^ 2 + (y - γ) ^ 2) ≤ y + γ ∧
      val = γ * ρ ^ 2 - ⟪μHat, w⟫ + (1 / 4 : ℝ) * y + β * z}

/-- Definitional expansion of `meanVarianceGelbrichSOCPSet`. -/
lemma meanVarianceGelbrichSOCPSet_def (ρ β : ℝ) (μHat : EuclideanSpace ℝ (Fin n))
    (SHat : Matrix (Fin n) (Fin n) ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    meanVarianceGelbrichSOCPSet ρ β μHat SHat w =
      {val : ℝ | ∃ γ y z : ℝ,
        0 ≤ γ ∧ 0 ≤ y ∧ 0 ≤ z ∧ β * y ≤ 1 ∧
          Real.sqrt (‖(2 : ℝ) • (CFC.sqrt SHat).toEuclideanLin w‖ ^ 2 + (z + β * y - 1) ^ 2) ≤
            z - β * y + 1 ∧
          Real.sqrt (‖(2 : ℝ) • w‖ ^ 2 + (y - γ) ^ 2) ≤ y + γ ∧
          val = γ * ρ ^ 2 - ⟪μHat, w⟫ + (1 / 4 : ℝ) * y + β * z} :=
  rfl

/-- Membership characterization for `meanVarianceGelbrichSOCPSet`. -/
@[grind =]
lemma mem_meanVarianceGelbrichSOCPSet_iff {ρ β : ℝ} {μHat : EuclideanSpace ℝ (Fin n)}
    {SHat : Matrix (Fin n) (Fin n) ℝ} {w : EuclideanSpace ℝ (Fin n)} {val : ℝ} :
    val ∈ meanVarianceGelbrichSOCPSet ρ β μHat SHat w ↔
      ∃ γ y z : ℝ,
        0 ≤ γ ∧ 0 ≤ y ∧ 0 ≤ z ∧ β * y ≤ 1 ∧
          Real.sqrt (‖(2 : ℝ) • (CFC.sqrt SHat).toEuclideanLin w‖ ^ 2 + (z + β * y - 1) ^ 2) ≤
            z - β * y + 1 ∧
          Real.sqrt (‖(2 : ℝ) • w‖ ^ 2 + (y - γ) ^ 2) ≤ y + γ ∧
          val = γ * ρ ^ 2 - ⟪μHat, w⟫ + (1 / 4 : ℝ) * y + β * z :=
  Iff.rfl

private lemma soc_hyperbolic_iff_sq_le {w : EuclideanSpace ℝ (Fin n)} {γ y : ℝ}
    (hγ : 0 ≤ γ) (hy : 0 ≤ y) :
    Real.sqrt (‖(2 : ℝ) • w‖ ^ 2 + (y - γ) ^ 2) ≤ y + γ ↔ ‖w‖ ^ 2 ≤ γ * y := by
  have h2w : ‖(2 : ℝ) • w‖ ^ 2 = 4 * ‖w‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mul_pow]; ring
  rw [h2w, Real.sqrt_le_iff]
  constructor
  · rintro ⟨_, hsq⟩; linarith
  · intro hle
    refine ⟨add_nonneg hy hγ, ?_⟩
    linarith

private lemma norm_cfc_sqrt_sq {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    (w : EuclideanSpace ℝ (Fin n)) :
    ‖(CFC.sqrt SHat).toEuclideanLin w‖ ^ 2 = ⟪w, SHat.toEuclideanLin w⟫ := by
  have hS : (CFC.sqrt SHat).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg SHat)
  have hSS : (CFC.sqrt SHat)ᴴ * CFC.sqrt SHat = SHat := by
    rw [hS.isHermitian.eq]
    exact CFC.sqrt_mul_sqrt_self SHat hSHat.nonneg
  rw [← real_inner_self_eq_norm_sq]
  have h1 : ⟪w, ((CFC.sqrt SHat)ᴴ * CFC.sqrt SHat).toEuclideanLin w⟫ =
      ⟪w, SHat.toEuclideanLin w⟫ := by rw [hSS]
  rwa [Matrix.toLpLin_mul, LinearMap.comp_apply,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right] at h1

private lemma soc_cov_hyperbolic_iff_inner_le {SHat : Matrix (Fin n) (Fin n) ℝ}
    (hSHat : SHat.PosSemidef) (w : EuclideanSpace ℝ (Fin n)) {β y z : ℝ}
    (hz : 0 ≤ z) (hby : β * y ≤ 1) :
    Real.sqrt (‖(2 : ℝ) • (CFC.sqrt SHat).toEuclideanLin w‖ ^ 2 + (z + β * y - 1) ^ 2) ≤
        z - β * y + 1 ↔
      ⟪w, SHat.toEuclideanLin w⟫ ≤ z * (1 - β * y) := by
  have h2w : ‖(2 : ℝ) • (CFC.sqrt SHat).toEuclideanLin w‖ ^ 2 = 4 * ⟪w, SHat.toEuclideanLin w⟫ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mul_pow, norm_cfc_sqrt_sq hSHat w]
    ring
  rw [h2w, Real.sqrt_le_iff]
  constructor
  · rintro ⟨_, hsq⟩; linarith
  · intro hle
    refine ⟨by linarith, ?_⟩
    linarith

private lemma supportFunU_le_dualVal [NeZero n] {ρ : ℝ} (hρ : 0 ≤ ρ)
    (μHat : EuclideanSpace ℝ (Fin n)) {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosDef)
    (q : EuclideanSpace ℝ (Fin n)) {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsSymm)
    {γ : ℝ} (hγ0 : 0 < γ)
    (hγ_max : Matrix.IsHermitian.maxEigenvalue (Matrix.isHermitian_iff_isSymm.mpr hQ) < γ) :
    supportFunU ρ μHat SHat q Q ≤
      ⟪q, μHat⟫ + ‖q‖ ^ 2 / (4 * γ) + γ * (ρ ^ 2 - SHat.trace) +
        γ ^ 2 * Matrix.trace ((γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Q)⁻¹ * SHat) := by
  set A := γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Q
  set M := CFC.sqrt SHat
  set Z : Matrix (Fin n) (Fin n) ℝ := γ ^ 2 • (M * A⁻¹ * M)
  have hblk := dual_block_Z_posSemidef (SHat := SHat) hQ hγ_max
  have hZtr : Z.trace = γ ^ 2 * (A⁻¹ * SHat).trace := by
    dsimp [Z]
    rw [Matrix.trace_smul, smul_eq_mul, Matrix.trace_mul_comm (M * A⁻¹) M,
      ← Matrix.mul_assoc, CFC.sqrt_mul_sqrt_self SHat hSHat.posSemidef.nonneg,
      Matrix.trace_mul_comm SHat A⁻¹]
  refine csSup_le ((meanCovBall_nonempty hρ μHat hSHat.posSemidef).image _) ?_
  rintro _ ⟨⟨μ, S⟩, hp, rfl⟩
  obtain ⟨hS, hGle⟩ := (mem_meanCovBall_iff_sq hρ).mp hp
  have hvec : ⟪q, μ - μHat⟫ ≤ ‖q‖ ^ 2 / (4 * γ) + γ * ‖μ - μHat‖ ^ 2 := by
    set d := μ - μHat
    have hcs := real_inner_le_norm q d
    have hsq : 4 * γ * (‖q‖ * ‖d‖) ≤ ‖q‖ ^ 2 + 4 * γ ^ 2 * ‖d‖ ^ 2 := by
      nlinarith [sq_nonneg (‖q‖ - 2 * γ * ‖d‖)]
    have hdiv := div_le_div_of_nonneg_right hsq (by positivity : (0 : ℝ) ≤ 4 * γ)
    have h4γ : (4 * γ * (‖q‖ * ‖d‖)) / (4 * γ) = ‖q‖ * ‖d‖ := by field_simp
    have hrhs : (‖q‖ ^ 2 + 4 * γ ^ 2 * ‖d‖ ^ 2) / (4 * γ) =
        ‖q‖ ^ 2 / (4 * γ) + γ * ‖d‖ ^ 2 := by field_simp
    linarith
  have hmat := trace_mul_le_of_posSemidef_fromBlocks hS hSHat.posSemidef hblk
  rw [hZtr] at hmat
  have hqμ : ⟪q, μ⟫ = ⟪q, μHat⟫ + ⟪q, μ - μHat⟫ := by rw [inner_sub_right]; ring
  rw [gelbrichDistSq_def] at hGle
  have hγG := mul_le_mul_of_nonneg_left hGle hγ0.le
  linarith

private lemma supportFunU_zero_eq_zero {ρ : ℝ} (hρ : 0 ≤ ρ)
    (μHat : EuclideanSpace ℝ (Fin n)) {SHat : Matrix (Fin n) (Fin n) ℝ}
    (hSHat : SHat.PosSemidef) :
    supportFunU ρ μHat SHat 0 0 = 0 := by
  refine le_antisymm (csSup_le ((meanCovBall_nonempty hρ μHat hSHat).image _)
    (by rintro _ ⟨p, _, rfl⟩; simp)) ?_
  obtain ⟨p, hp⟩ := meanCovBall_nonempty hρ μHat hSHat
  exact le_trans (by simp) (le_supportFunU_of_mem hρ hSHat hp 0 0)

/-- **SOCP representation of `supportFunU`** at `(-w, β • w wᵀ)` (core of Theorem 12). -/
theorem supportFunU_meanVariance_eq_socp {ρ β : ℝ} (hρ : 0 ≤ ρ) (hβ : 0 < β)
    (μHat : EuclideanSpace ℝ (Fin n)) {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosDef)
    (w : EuclideanSpace ℝ (Fin n)) :
    supportFunU ρ μHat SHat (-w) (β • Matrix.vecMulVec w.ofLp w.ofLp) =
      sInf (meanVarianceGelbrichSOCPSet ρ β μHat SHat w) := by
  let Q := β • Matrix.vecMulVec w.ofLp w.ofLp
  have hQ : Q.IsSymm := isSymm_smul_vecMulVec β w
  have hweak : ∀ val ∈ meanVarianceGelbrichSOCPSet ρ β μHat SHat w,
      supportFunU ρ μHat SHat (-w) Q ≤ val := by
    rintro val ⟨γ, y, z, hγ, hy, hz, hby, hsoc1, hsoc2, rfl⟩
    by_cases hw : w = 0
    · have hQ0 : Q = 0 := by ext i j; simp [Q, hw]
      have hsup0 : supportFunU ρ μHat SHat (-w) Q = 0 := by
        rw [hw, neg_zero, hQ0]
        exact supportFunU_zero_eq_zero hρ μHat hSHat.posSemidef
      rw [hsup0, hw, inner_zero_right, sub_zero]
      positivity
    · have : NeZero n := ⟨fun hn0 ↦ hw (by subst hn0; exact Subsingleton.elim w 0)⟩
      have hnorm2_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw)
      have hquad_pos : 0 < ⟪w, SHat.toEuclideanLin w⟫ := by
        have hmin := Matrix.IsHermitian.minEigenvalue_mul_norm_sq_le_re_inner hSHat.isHermitian w
        rw [RCLike.re_to_real] at hmin
        exact lt_of_lt_of_le (mul_pos (Matrix.PosDef.minEigenvalue_pos hSHat) hnorm2_pos) hmin
      have hle_γy : ‖w‖ ^ 2 ≤ γ * y := (soc_hyperbolic_iff_sq_le hγ hy).mp hsoc2
      have hle_z1 : ⟪w, SHat.toEuclideanLin w⟫ ≤ z * (1 - β * y) :=
        (soc_cov_hyperbolic_iff_inner_le hSHat.posSemidef w hz hby).mp hsoc1
      have hγ_pos : 0 < γ := by
        rcases eq_or_lt_of_le hγ with rfl | hpos
        · exfalso; linarith
        · exact hpos
      have hy_pos : 0 < y := by
        rcases eq_or_lt_of_le hy with rfl | hpos
        · exfalso; linarith
        · exact hpos
      have hby_lt : β * y < 1 := by
        by_contra hge
        have h1 : 1 - β * y ≤ 0 := by linarith
        have h2 : z * (1 - β * y) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hz h1
        linarith
      have hden_pos : 0 < γ - β * ‖w‖ ^ 2 := by
        have h1 : β * ‖w‖ ^ 2 ≤ β * (γ * y) := mul_le_mul_of_nonneg_left hle_γy hβ.le
        have h2 : β * (γ * y) = γ * (β * y) := by ring
        nlinarith
      have hγ_max : Matrix.IsHermitian.maxEigenvalue (Matrix.isHermitian_iff_isSymm.mpr hQ) <
          γ := by
        rw [Matrix.IsHermitian.maxEigenvalue_def, maxEigenvalue_smul_vecMulVec hβ.le w]
        linarith
      have hdual := supportFunU_le_dualVal hρ μHat hSHat (-w) hQ hγ_pos hγ_max
      have htr := trace_resolvent_smul_vecMulVec_mul SHat hSHat.isHermitian.isSymm w hγ_pos.ne'
        hden_pos.ne'
      have htr' : γ ^ 2 * Matrix.trace ((γ • (1 : Matrix (Fin n) (Fin n) ℝ) - Q)⁻¹ * SHat) =
          γ * SHat.trace + (γ * β / (γ - β * ‖w‖ ^ 2)) * ⟪w, SHat.toEuclideanLin w⟫ := by
        dsimp [Q]; linarith
      have hnorm_neg : ‖-w‖ ^ 2 = ‖w‖ ^ 2 := norm_neg w ▸ rfl
      have hinner_neg : ⟪-w, μHat⟫ = -⟪μHat, w⟫ := by rw [inner_neg_left, real_inner_comm]
      have hy_bd : ‖w‖ ^ 2 / (4 * γ) ≤ (1 / 4 : ℝ) * y := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have h1by_pos : 0 < 1 - β * y := by linarith
      have hz_bd : (γ * β / (γ - β * ‖w‖ ^ 2)) * ⟪w, SHat.toEuclideanLin w⟫ ≤ β * z := by
        have hden_le : γ * (1 - β * y) ≤ γ - β * ‖w‖ ^ 2 := by nlinarith
        have hfrac : γ * β / (γ - β * ‖w‖ ^ 2) ≤ β / (1 - β * y) := by
          rw [div_le_div_iff₀ hden_pos h1by_pos]
          nlinarith
        have h_s : ⟪w, SHat.toEuclideanLin w⟫ / (1 - β * y) ≤ z := (div_le_iff₀ h1by_pos).mpr hle_z1
        calc (γ * β / (γ - β * ‖w‖ ^ 2)) * ⟪w, SHat.toEuclideanLin w⟫
            ≤ (β / (1 - β * y)) * ⟪w, SHat.toEuclideanLin w⟫ :=
              mul_le_mul_of_nonneg_right hfrac hquad_pos.le
          _ = β * (⟪w, SHat.toEuclideanLin w⟫ / (1 - β * y)) := by ring
          _ ≤ β * z := mul_le_mul_of_nonneg_left h_s hβ.le
      rw [hnorm_neg, hinner_neg, htr'] at hdual
      linarith
  have hBdd : BddBelow (meanVarianceGelbrichSOCPSet ρ β μHat SHat w) :=
    ⟨supportFunU ρ μHat SHat (-w) Q, hweak⟩
  by_cases hw : w = 0
  · have hQ0 : Q = 0 := by ext i j; simp [Q, hw]
    have hsup0 : supportFunU ρ μHat SHat (-w) Q = 0 := by
      rw [hw, neg_zero, hQ0]
      exact supportFunU_zero_eq_zero hρ μHat hSHat.posSemidef
    have h0_mem : (0 : ℝ) ∈ meanVarianceGelbrichSOCPSet ρ β μHat SHat w := by
      refine ⟨0, 0, 0, le_rfl, le_rfl, le_rfl, by simp, ?_, ?_, ?_⟩
      · simp [hw]
      · simp [hw]
      · simp [hw]
    change supportFunU ρ μHat SHat (-w) Q = sInf (meanVarianceGelbrichSOCPSet ρ β μHat SHat w)
    rw [hsup0]
    exact le_antisymm (le_csInf ⟨0, h0_mem⟩ (fun v hv ↦ by simpa [hsup0] using hweak v hv))
      (csInf_le hBdd h0_mem)
  · have : NeZero n := ⟨fun hn0 ↦ hw (by subst hn0; exact Subsingleton.elim w 0)⟩
    by_cases hρ0 : ρ = 0
    · subst hρ0
      have hball0 : meanCovBall 0 μHat SHat = {(μHat, SHat)} := by
        ext ⟨μ, S₀⟩
        simp only [mem_meanCovBall_iff, mem_singleton_iff, Prod.ext_iff]
        refine ⟨fun ⟨hS₀, hgb⟩ ↦ ?_, ?_⟩
        · have h0 : gelbrichDistSq μ μHat S₀ SHat = 0 := by
            have hsq : gelbrichDist μ μHat S₀ SHat ^ 2 ≤ 0 := by
              nlinarith [gelbrichDist_nonneg μ μHat S₀ SHat]
            rw [gelbrichDist_sq hS₀ hSHat.posSemidef] at hsq
            exact le_antisymm hsq (gelbrichDistSq_nonneg hS₀ hSHat.posSemidef)
          exact eq_of_gelbrichDistSq_eq_zero hS₀ hSHat.posSemidef h0
        · rintro ⟨hμ, hS⟩
          rw [hμ, hS]
          exact ⟨hSHat.posSemidef, by rw [gelbrichDist_self μHat hSHat.posSemidef]⟩
      have hsup0 : supportFunU 0 μHat SHat (-w) Q =
          -⟪μHat, w⟫ + β * ⟪w, SHat.toEuclideanLin w⟫ := by
        rw [supportFunU_def, hball0, Set.image_singleton, csSup_singleton, inner_neg_left,
          real_inner_comm w μHat, trace_smul_vecMulVec_mul β w hSHat.isHermitian.isSymm]
      have happrox : ∀ δ : ℝ, 0 < δ →
          sInf (meanVarianceGelbrichSOCPSet 0 β μHat SHat w) ≤
            supportFunU 0 μHat SHat (-w) Q + δ := by
        intro δ hδ
        set s : ℝ := ⟪w, SHat.toEuclideanLin w⟫
        have hs_nn : 0 ≤ s := inner_posSemidef_nonneg_of_psd hSHat.posSemidef w
        let C : ℝ := 1 / 4 + 2 * β ^ 2 * s + 1
        have hC_pos : 0 < C := by dsimp [C]; positivity
        let y : ℝ := min (1 / (2 * β)) (δ / C)
        have hy_pos : 0 < y := lt_min (by positivity) (div_pos hδ hC_pos)
        have hy_half : y ≤ 1 / (2 * β) := min_le_left _ _
        have hy_δ : y ≤ δ / C := min_le_right _ _
        have hby_half : β * y ≤ 1 / 2 := by
          calc β * y ≤ β * (1 / (2 * β)) := mul_le_mul_of_nonneg_left hy_half hβ.le
            _ = 1 / 2 := by field_simp
        have hby_le1 : β * y ≤ 1 := by linarith
        have h1by_ge : (1 / 2 : ℝ) ≤ 1 - β * y := by linarith
        have h1by_pos : 0 < 1 - β * y := by linarith
        let γ : ℝ := ‖w‖ ^ 2 / y
        let z : ℝ := s / (1 - β * y)
        have hγ_nn : 0 ≤ γ := div_nonneg (sq_nonneg _) hy_pos.le
        have hz_nn : 0 ≤ z := div_nonneg hs_nn h1by_pos.le
        have hsoc2 : Real.sqrt (‖(2 : ℝ) • w‖ ^ 2 + (y - γ) ^ 2) ≤ y + γ :=
          (soc_hyperbolic_iff_sq_le hγ_nn hy_pos.le).mpr
            (by dsimp [γ]; rw [div_mul_cancel₀ _ hy_pos.ne'])
        have hsoc1 : Real.sqrt (‖(2 : ℝ) • (CFC.sqrt SHat).toEuclideanLin w‖ ^ 2 +
            (z + β * y - 1) ^ 2) ≤ z - β * y + 1 :=
          (soc_cov_hyperbolic_iff_inner_le hSHat.posSemidef w hz_nn hby_le1).mpr
            (by dsimp [z]; rw [div_mul_cancel₀ _ h1by_pos.ne'])
        let val : ℝ := γ * (0 : ℝ) ^ 2 - ⟪μHat, w⟫ + (1 / 4 : ℝ) * y + β * z
        have hmem : val ∈ meanVarianceGelbrichSOCPSet 0 β μHat SHat w :=
          ⟨γ, y, z, hγ_nn, hy_pos.le, hz_nn, hby_le1, hsoc1, hsoc2, rfl⟩
        have hval_le : val ≤ supportFunU 0 μHat SHat (-w) Q + δ := by
          have hz_diff : β * z - β * s = β ^ 2 * s * y / (1 - β * y) := by
            dsimp [z]; field_simp; ring
          have hterm2 : β ^ 2 * s * y / (1 - β * y) ≤ 2 * β ^ 2 * s * y := by
            rw [div_le_iff₀ h1by_pos]
            nlinarith [mul_nonneg (by positivity : 0 ≤ β ^ 2 * s) hy_pos.le]
          have hC_le : (1 / 4 + 2 * β ^ 2 * s) * y ≤ δ := by
            calc (1 / 4 + 2 * β ^ 2 * s) * y ≤ C * y :=
                  mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) hy_pos.le
              _ ≤ C * (δ / C) := mul_le_mul_of_nonneg_left hy_δ hC_pos.le
              _ = δ := by field_simp
          dsimp [val]
          rw [hsup0]; linarith
        exact (csInf_le hBdd hmem).trans hval_le
      have hSOCP_ne : (meanVarianceGelbrichSOCPSet 0 β μHat SHat w).Nonempty := by
        have hy0_pos : (0 : ℝ) < 1 / (2 * β) := by positivity
        let y₀ : ℝ := 1 / (2 * β)
        let γ₀ : ℝ := ‖w‖ ^ 2 / y₀
        let z₀ : ℝ := ⟪w, SHat.toEuclideanLin w⟫ / (1 - β * y₀)
        have hby₀ : β * y₀ ≤ 1 := by dsimp [y₀]; field_simp; norm_num
        have h1by₀ : 0 < 1 - β * y₀ := by dsimp [y₀]; field_simp; norm_num
        have hz₀ : 0 ≤ z₀ :=
          div_nonneg (inner_posSemidef_nonneg_of_psd hSHat.posSemidef w) h1by₀.le
        have hγ₀ : 0 ≤ γ₀ := div_nonneg (sq_nonneg _) hy0_pos.le
        refine ⟨_, γ₀, y₀, z₀, hγ₀, hy0_pos.le, hz₀, hby₀, ?_, ?_, rfl⟩
        · exact (soc_cov_hyperbolic_iff_inner_le hSHat.posSemidef w hz₀ hby₀).mpr
            (by dsimp [z₀]; rw [div_mul_cancel₀ _ h1by₀.ne'])
        · exact (soc_hyperbolic_iff_sq_le hγ₀ hy0_pos.le).mpr
            (by dsimp [γ₀]; rw [div_mul_cancel₀ _ hy0_pos.ne'])
      change supportFunU 0 μHat SHat (-w) Q = sInf (meanVarianceGelbrichSOCPSet 0 β μHat SHat w)
      exact le_antisymm (le_csInf hSOCP_ne hweak) (le_of_forall_pos_le_add happrox)
    · have hρ_pos : 0 < ρ := lt_of_le_of_ne hρ (Ne.symm hρ0)
      obtain ⟨γStar, ⟨hγ_gt, _, _, hsup_eq, _, _⟩, _⟩ :=
        existsUnique_maximizer_supportFunU hρ_pos μHat hSHat (-w) hQ (Or.inl (neg_ne_zero.mpr hw))
      have hlam_eq : Matrix.IsHermitian.eigenvalues₀ (Matrix.isHermitian_iff_isSymm.mpr hQ)
          ⟨0, Fintype.card_pos⟩ = β * ‖w‖ ^ 2 :=
        maxEigenvalue_smul_vecMulVec hβ.le w
      rw [hlam_eq, max_eq_left (mul_nonneg hβ.le (sq_nonneg ‖w‖))] at hγ_gt
      have hγ_pos : 0 < γStar := lt_of_le_of_lt (mul_nonneg hβ.le (sq_nonneg ‖w‖)) hγ_gt
      have hden_pos : 0 < γStar - β * ‖w‖ ^ 2 := sub_pos.mpr hγ_gt
      let yStar : ℝ := ‖w‖ ^ 2 / γStar
      have hyStar_nn : 0 ≤ yStar := div_nonneg (sq_nonneg _) hγ_pos.le
      have h1by_eq : 1 - β * yStar = (γStar - β * ‖w‖ ^ 2) / γStar := by
        dsimp [yStar]; field_simp
      have h1by_pos : 0 < 1 - β * yStar := by rw [h1by_eq]; exact div_pos hden_pos hγ_pos
      have hby_le1 : β * yStar ≤ 1 := by linarith
      let zStar : ℝ := ⟪w, SHat.toEuclideanLin w⟫ / (1 - β * yStar)
      have hzStar_nn : 0 ≤ zStar :=
        div_nonneg (inner_posSemidef_nonneg_of_psd hSHat.posSemidef w) h1by_pos.le
      have hsoc2 : Real.sqrt (‖(2 : ℝ) • w‖ ^ 2 + (yStar - γStar) ^ 2) ≤ yStar + γStar :=
        (soc_hyperbolic_iff_sq_le hγ_pos.le hyStar_nn).mpr
          (by dsimp [yStar]; rw [mul_div_cancel₀ _ hγ_pos.ne'])
      have hsoc1 : Real.sqrt (‖(2 : ℝ) • (CFC.sqrt SHat).toEuclideanLin w‖ ^ 2 +
          (zStar + β * yStar - 1) ^ 2) ≤ zStar - β * yStar + 1 :=
        (soc_cov_hyperbolic_iff_inner_le hSHat.posSemidef w hzStar_nn hby_le1).mpr
          (by dsimp [zStar]; rw [div_mul_cancel₀ _ h1by_pos.ne'])
      have htr := trace_resolvent_smul_vecMulVec_mul SHat hSHat.isHermitian.isSymm w hγ_pos.ne'
        hden_pos.ne'
      have hbz_eq : β * zStar =
          γStar ^ 2 * Matrix.trace ((γStar • (1 : Matrix (Fin n) (Fin n) ℝ) - Q)⁻¹ * SHat) -
            γStar * SHat.trace := by
        rw [htr]
        dsimp [zStar]
        rw [h1by_eq]
        field_simp
      have hy_term : ‖w‖ ^ 2 / (4 * γStar) = (1 / 4 : ℝ) * yStar := by dsimp [yStar]; ring
      have hval_eq : supportFunU ρ μHat SHat (-w) Q =
          γStar * ρ ^ 2 - ⟪μHat, w⟫ + (1 / 4 : ℝ) * yStar + β * zStar := by
        rw [hsup_eq, inner_neg_left, real_inner_comm w μHat, norm_neg, hy_term, hbz_eq]
        ring
      have hmem : supportFunU ρ μHat SHat (-w) Q ∈
          meanVarianceGelbrichSOCPSet ρ β μHat SHat w :=
        ⟨γStar, yStar, zStar, hγ_pos.le, hyStar_nn, hzStar_nn, hby_le1, hsoc1, hsoc2, hval_eq⟩
      change supportFunU ρ μHat SHat (-w) Q = sInf (meanVarianceGelbrichSOCPSet ρ β μHat SHat w)
      exact le_antisymm (le_csInf ⟨_, hmem⟩ hweak) (csInf_le hBdd hmem)

/-- **Theorem 12 (`theorem:meanvar`, `eq:MV:refor`) — Gelbrich risk SOCP reformulation** on
`M2 n`: for `β > 0`, `ρ ≥ 0`, and `SHat ≻ 0`, the Gelbrich mean-variance risk of `-⟪w, ξ⟫`
coincides with the infimum of the second-order cone program `meanVarianceGelbrichSOCPSet`. -/
theorem worstCaseRisk_meanVariance_gelbrich_eq_socp {ρ β : ℝ} (hρ : 0 ≤ ρ) (hβ : 0 < β)
    (μHat : EuclideanSpace ℝ (Fin n)) {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosDef)
    (w : EuclideanSpace ℝ (Fin n)) :
    sSup ((fun Q ↦ meanVarianceRisk β Q (fun ξ ↦ -⟪w, ξ⟫)) ''
        gelbrichAmbiguitySet (M2 n) ρ μHat SHat) =
      sInf (meanVarianceGelbrichSOCPSet ρ β μHat SHat w) := by
  rw [worstCaseRisk_meanVariance_gelbrich_eq_supportFunU_M2 ρ β μHat SHat w,
    supportFunU_meanVariance_eq_socp hρ hβ μHat hSHat w]

/-- **Theorem 12 (`theorem:meanvar`) — Structural Gelbrich risk SOCP reformulation**:
holds for any structural ambiguity set `S` containing a nominal `P_hat` with positive definite
covariance. -/
theorem worstCaseRisk_meanVariance_gelbrich_eq_socp_of_structural
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hS : IsStructuralAmbiguitySet S)
    {P_hat : Measure (EuclideanSpace ℝ (Fin n))} (hP : P_hat ∈ S)
    (hcov : (TauCeti.covMatrix P_hat).PosDef)
    {ρ β : ℝ} (hρ : 0 ≤ ρ) (hβ : 0 < β)
    (μHat : EuclideanSpace ℝ (Fin n)) {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosDef)
    (w : EuclideanSpace ℝ (Fin n)) :
    sSup ((fun Q ↦ meanVarianceRisk β Q (fun ξ ↦ -⟪w, ξ⟫)) ''
        gelbrichAmbiguitySet S ρ μHat SHat) =
      sInf (meanVarianceGelbrichSOCPSet ρ β μHat SHat w) := by
  rw [worstCaseRisk_meanVariance_gelbrich_eq_supportFunU_of_structural hS hP hcov ρ β μHat SHat w,
    supportFunU_meanVariance_eq_socp hρ hβ μHat hSHat w]

/-- **Theorem 12 (`theorem:meanvar`) — Wasserstein risk SOCP reformulation**: for any structural
ambiguity set `S` containing `P_hat` (in particular `M2 n` or `gaussianAmbiguitySet n`) with
`(TauCeti.covMatrix P_hat).PosDef`, `β > 0`, and `ρ ≥ 0`, the Wasserstein mean-variance risk of
`-⟪w, ξ⟫` equals the infimum of `meanVarianceGelbrichSOCPSet`. -/
theorem worstCaseRisk_meanVariance_wasserstein_eq_socp
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hS : IsStructuralAmbiguitySet S)
    {P_hat : Measure (EuclideanSpace ℝ (Fin n))} (hP : P_hat ∈ S)
    (hSHat : (TauCeti.covMatrix P_hat).PosDef) {ρ β : ℝ} (hρ : 0 ≤ ρ) (hβ : 0 < β)
    (w : EuclideanSpace ℝ (Fin n)) :
    sSup ((fun Q ↦ meanVarianceRisk β Q (fun ξ ↦ -⟪w, ξ⟫)) ''
        wassersteinAmbiguitySet S ρ P_hat) =
      sInf (meanVarianceGelbrichSOCPSet ρ β (∫ x, x ∂P_hat) (TauCeti.covMatrix P_hat) w) := by
  rw [worstCaseRisk_meanVariance_wasserstein_eq_gelbrich hS hP hSHat ρ β w,
    worstCaseRisk_meanVariance_gelbrich_eq_socp_of_structural hS hP hSHat hρ hβ _ hSHat w]

/-- **Theorem 12 (`theorem:meanvar`) — Single-step generated Wasserstein SOCP reformulation**:
also holds for `S = generatedPreStructuralSet P_hat` when `P_hat ∈ M2 n` and
`(TauCeti.covMatrix P_hat).PosDef`. -/
theorem worstCaseRisk_meanVariance_wasserstein_eq_socp_generated
    {P_hat : Measure (EuclideanSpace ℝ (Fin n))} (hP : P_hat ∈ M2 n)
    (hSHat : (TauCeti.covMatrix P_hat).PosDef) {ρ β : ℝ} (hρ : 0 ≤ ρ) (hβ : 0 < β)
    (w : EuclideanSpace ℝ (Fin n)) :
    sSup ((fun Q ↦ meanVarianceRisk β Q (fun ξ ↦ -⟪w, ξ⟫)) ''
        wassersteinAmbiguitySet (generatedPreStructuralSet P_hat) ρ P_hat) =
      sInf (meanVarianceGelbrichSOCPSet ρ β (∫ x, x ∂P_hat) (TauCeti.covMatrix P_hat) w) := by
  rw [worstCaseRisk_wasserstein_eq_gelbrich hP ρ hSHat,
    worstCaseRisk_meanVariance_gelbrich_eq_supportFunU
      (generatedPreStructuralSet_subset_M2 hP) ρ β (∫ x, x ∂P_hat) (TauCeti.covMatrix P_hat)
      (fun p hp ↦ nonempty_structuredChebyshevSet_generatedPreStructuralSet hP hSHat p.1 hp.1) w,
    supportFunU_meanVariance_eq_socp hρ hβ (∫ x, x ∂P_hat) hSHat w]

end MeanVarianceSOCP

/-! ### 5. Worst-Case Moments (Proposition 15, `prop:WC:meanvar`) -/

section WorstCaseMomentsMeanVar

variable {n : ℕ}

private lemma eq_of_foc_meanVariance [NeZero n] {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β)
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosDef)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0) {γ₁ γ₂ : ℝ}
    (h1_gt : β * ‖w‖ ^ 2 < γ₁)
    (h1_foc : ‖w‖ ^ 2 / (4 * γ₁ ^ 2) + Matrix.trace (SHat * ((1 : Matrix (Fin n) (Fin n) ℝ) -
      γ₁ • (γ₁ • (1 : Matrix (Fin n) (Fin n) ℝ) -
        β • Matrix.vecMulVec w.ofLp w.ofLp)⁻¹) ^ 2) = ρ ^ 2)
    (h2_gt : β * ‖w‖ ^ 2 < γ₂)
    (h2_foc : ‖w‖ ^ 2 / (4 * γ₂ ^ 2) + Matrix.trace (SHat * ((1 : Matrix (Fin n) (Fin n) ℝ) -
      γ₂ • (γ₂ • (1 : Matrix (Fin n) (Fin n) ℝ) -
        β • Matrix.vecMulVec w.ofLp w.ofLp)⁻¹) ^ 2) = ρ ^ 2) :
    γ₁ = γ₂ := by
  obtain ⟨_, _, huniq_foc⟩ :=
    existsUnique_foc_supportFunU hρ hSHat (-w) (isSymm_smul_vecMulVec β w)
      (Or.inl (neg_ne_zero.mpr hw))
  have hlam := maxEigenvalue_smul_vecMulVec hβ.le w
  have h1 := huniq_foc γ₁ ⟨by rwa [hlam, max_eq_left (mul_nonneg hβ.le (sq_nonneg _))],
    by simpa only [norm_neg] using h1_foc⟩
  have h2 := huniq_foc γ₂ ⟨by rwa [hlam, max_eq_left (mul_nonneg hβ.le (sq_nonneg _))],
    by simpa only [norm_neg] using h2_foc⟩
  exact h1.trans h2.symm

/-- **Proposition 15 (`prop:WC:meanvar`, `arxiv.tex:2448–2458`) — Worst-case moments for
mean-variance risk**: for any structural ambiguity set `S` containing a nominal distribution
`P_hat` with positive definite covariance, and for `β > 0`, `SHat ≻ 0`, `w ≠ 0`, and `ρ > 0`,
there exists a unique multiplier `γStar > β * ‖w‖²` solving the first-order equation, and every
distribution `QStar ∈ gelbrichAmbiguitySet S ρ μHat SHat` attaining the Gelbrich mean-variance risk
of `-⟪w, ξ⟫` shares the unique mean `μHat - (1 / (2 * γStar)) • w` and unique covariance
`(1 - (β / γStar) • w wᵀ)⁻¹ * SHat * (1 - (β / γStar) • w wᵀ)⁻¹`. -/
theorem worstCaseMoments_meanVariance_gelbrich_of_structural [NeZero n]
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hS : IsStructuralAmbiguitySet S)
    {P_hat : Measure (EuclideanSpace ℝ (Fin n))} (hP : P_hat ∈ S)
    (hcov : (TauCeti.covMatrix P_hat).PosDef)
    {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β)
    (μHat : EuclideanSpace ℝ (Fin n)) {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosDef)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0) :
    (∃! γStar : ℝ,
      β * ‖w‖ ^ 2 < γStar ∧
        ‖w‖ ^ 2 / (4 * γStar ^ 2) +
          Matrix.trace (SHat * ((1 : Matrix (Fin n) (Fin n) ℝ) -
            γStar • (γStar • (1 : Matrix (Fin n) (Fin n) ℝ) -
              β • Matrix.vecMulVec w.ofLp w.ofLp)⁻¹) ^ 2) = ρ ^ 2) ∧
      (∀ γStar : ℝ,
        β * ‖w‖ ^ 2 < γStar →
        ‖w‖ ^ 2 / (4 * γStar ^ 2) +
          Matrix.trace (SHat * ((1 : Matrix (Fin n) (Fin n) ℝ) -
            γStar • (γStar • (1 : Matrix (Fin n) (Fin n) ℝ) -
              β • Matrix.vecMulVec w.ofLp w.ofLp)⁻¹) ^ 2) = ρ ^ 2 →
        let μStar := μHat - (1 / (2 * γStar)) • w
        let SStar := ((1 : Matrix (Fin n) (Fin n) ℝ) -
            (β / γStar) • Matrix.vecMulVec w.ofLp w.ofLp)⁻¹ * SHat *
          ((1 : Matrix (Fin n) (Fin n) ℝ) -
            (β / γStar) • Matrix.vecMulVec w.ofLp w.ofLp)⁻¹
        (μStar, SStar) ∈ meanCovBall ρ μHat SHat ∧
          (∀ QStar ∈ gelbrichAmbiguitySet S ρ μHat SHat,
            meanVarianceRisk β QStar (fun ξ ↦ -⟪w, ξ⟫) =
              sSup ((fun Q ↦ meanVarianceRisk β Q (fun ξ ↦ -⟪w, ξ⟫)) ''
                gelbrichAmbiguitySet S ρ μHat SHat) →
            ∫ x, x ∂QStar = μStar ∧ TauCeti.covMatrix QStar = SStar)) := by
  have hsup_eq :=
    worstCaseRisk_meanVariance_gelbrich_eq_supportFunU_of_structural hS hP hcov ρ β μHat SHat w
  let Q := β • Matrix.vecMulVec w.ofLp w.ofLp
  have hQ : Q.IsSymm := isSymm_smul_vecMulVec β w
  have hlam : Matrix.IsHermitian.eigenvalues₀ (Matrix.isHermitian_iff_isSymm.mpr hQ)
      ⟨0, Fintype.card_pos⟩ = β * ‖w‖ ^ 2 :=
    maxEigenvalue_smul_vecMulVec hβ.le w
  obtain ⟨γ₀, ⟨hγ_gt, hfoc, hmem_Star, _, hmax_iff, _⟩, _⟩ :=
    existsUnique_maximizer_supportFunU hρ μHat hSHat (-w) hQ (Or.inl (neg_ne_zero.mpr hw))
  rw [hlam, max_eq_left (mul_nonneg hβ.le (sq_nonneg ‖w‖))] at hγ_gt
  have hfoc₀ : ‖w‖ ^ 2 / (4 * γ₀ ^ 2) + Matrix.trace (SHat * ((1 : Matrix (Fin n) (Fin n) ℝ) -
      γ₀ • (γ₀ • (1 : Matrix (Fin n) (Fin n) ℝ) - Q)⁻¹) ^ 2) = ρ ^ 2 := by
    simpa only [norm_neg] using hfoc
  refine ⟨⟨γ₀, ⟨hγ_gt, hfoc₀⟩, fun γ' ⟨hγ'_gt, hfoc'⟩ ↦
      eq_of_foc_meanVariance hρ hβ hSHat hw hγ'_gt hfoc' hγ_gt hfoc₀⟩,
    fun γStar hγStar_gt hfocStar ↦ ?_⟩
  obtain rfl : γStar = γ₀ :=
    eq_of_foc_meanVariance hρ hβ hSHat hw hγStar_gt hfocStar hγ_gt hfoc₀
  have hμ_eq : μHat + (1 / (2 * γStar)) • (-w) = μHat - (1 / (2 * γStar)) • w := by
    rw [smul_neg, ← sub_eq_add_neg]
  have hS_eq : (1 : Matrix (Fin n) (Fin n) ℝ) - (1 / γStar) • Q =
      1 - (β / γStar) • Matrix.vecMulVec w.ofLp w.ofLp := by
    dsimp [Q]; rw [smul_smul, one_div_mul_eq_div]
  refine ⟨by simpa only [hμ_eq, hS_eq] using hmem_Star, fun QStar hQStar hatt ↦ ?_⟩
  have hQStar_eval : meanVarianceRisk β QStar (fun ξ ↦ -⟪w, ξ⟫) =
      ⟪-w, ∫ x, x ∂QStar⟫ + Matrix.trace (Q * TauCeti.covMatrix QStar) := by
    rw [meanVarianceRisk_neg_inner β (hS.mem_M2 hQStar.1) w, inner_neg_left,
      real_inner_comm w (∫ x, x ∂QStar),
      trace_smul_vecMulVec_mul β w hQStar.2.1.isHermitian.isSymm]
  rw [hsup_eq, hQStar_eval] at hatt
  have hp := (hmax_iff (∫ x, x ∂QStar, TauCeti.covMatrix QStar) hQStar.2).mp hatt
  rw [hμ_eq, hS_eq] at hp
  exact Prod.ext_iff.mp hp

/-- Existence of an extremal Gaussian distribution attaining the Gelbrich mean-variance risk in
`gaussianAmbiguitySet n` (hence also in `M2 n`). -/
theorem exists_worstCaseDist_meanVariance_gelbrich_gaussian
    {ρ β : ℝ} (hρ : 0 ≤ ρ) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosDef) (w : EuclideanSpace ℝ (Fin n)) :
    ∃ QStar ∈ gelbrichAmbiguitySet (gaussianAmbiguitySet n) ρ μHat SHat,
      meanVarianceRisk β QStar (fun ξ ↦ -⟪w, ξ⟫) =
        sSup ((fun Q ↦ meanVarianceRisk β Q (fun ξ ↦ -⟪w, ξ⟫)) ''
          gelbrichAmbiguitySet (gaussianAmbiguitySet n) ρ μHat SHat) := by
  obtain ⟨p, hp_mem, hp_max⟩ := exists_maximizer_supportFunU hρ μHat hSHat.posSemidef (-w)
    (β • Matrix.vecMulVec w.ofLp w.ofLp)
  have hQ₀_mem : multivariateGaussian p.1 p.2 ∈
      gelbrichAmbiguitySet (gaussianAmbiguitySet n) ρ μHat SHat := by
    refine ⟨⟨p.1, p.2, hp_mem.1, rfl⟩, ?_⟩
    show (∫ x, x ∂multivariateGaussian p.1 p.2,
        TauCeti.covMatrix (multivariateGaussian p.1 p.2)) ∈ meanCovBall ρ μHat SHat
    rw [ProbabilityTheory.integral_id_multivariateGaussian,
      TauCeti.Probability.covMatrix_multivariateGaussian p.1 hp_mem.1]
    exact hp_mem
  have hQ₀_M2 : multivariateGaussian p.1 p.2 ∈ M2 n :=
    (isStableAmbiguitySet_gaussianAmbiguitySet n).subset_M2 hQ₀_mem.1
  refine ⟨multivariateGaussian p.1 p.2, hQ₀_mem, ?_⟩
  rw [worstCaseRisk_meanVariance_gelbrich_eq_supportFunU_gaussian,
    meanVarianceRisk_neg_inner β hQ₀_M2 w, ProbabilityTheory.integral_id_multivariateGaussian,
    TauCeti.Probability.covMatrix_multivariateGaussian p.1 hp_mem.1, ← hp_max, inner_neg_left,
    real_inner_comm w p.1, trace_smul_vecMulVec_mul β w hp_mem.1.isHermitian.isSymm]

/-- **Proposition 15 (`prop:WC:meanvar`)** specialized to `S = M2 n`, also certifying that an
extremal distribution attaining the Gelbrich mean-variance risk exists. -/
theorem worstCaseMoments_meanVariance_gelbrich_M2 [NeZero n]
    {ρ β : ℝ} (hρ : 0 < ρ) (hβ : 0 < β)
    (μHat : EuclideanSpace ℝ (Fin n)) {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosDef)
    {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0) :
    (∃! γStar : ℝ,
      β * ‖w‖ ^ 2 < γStar ∧
        ‖w‖ ^ 2 / (4 * γStar ^ 2) +
          Matrix.trace (SHat * ((1 : Matrix (Fin n) (Fin n) ℝ) -
            γStar • (γStar • (1 : Matrix (Fin n) (Fin n) ℝ) -
              β • Matrix.vecMulVec w.ofLp w.ofLp)⁻¹) ^ 2) = ρ ^ 2) ∧
      (∀ γStar : ℝ,
        β * ‖w‖ ^ 2 < γStar →
        ‖w‖ ^ 2 / (4 * γStar ^ 2) +
          Matrix.trace (SHat * ((1 : Matrix (Fin n) (Fin n) ℝ) -
            γStar • (γStar • (1 : Matrix (Fin n) (Fin n) ℝ) -
              β • Matrix.vecMulVec w.ofLp w.ofLp)⁻¹) ^ 2) = ρ ^ 2 →
        let μStar := μHat - (1 / (2 * γStar)) • w
        let SStar := ((1 : Matrix (Fin n) (Fin n) ℝ) -
            (β / γStar) • Matrix.vecMulVec w.ofLp w.ofLp)⁻¹ * SHat *
          ((1 : Matrix (Fin n) (Fin n) ℝ) -
            (β / γStar) • Matrix.vecMulVec w.ofLp w.ofLp)⁻¹
        (∃ QStar ∈ gelbrichAmbiguitySet (M2 n) ρ μHat SHat,
          meanVarianceRisk β QStar (fun ξ ↦ -⟪w, ξ⟫) =
            sSup ((fun Q ↦ meanVarianceRisk β Q (fun ξ ↦ -⟪w, ξ⟫)) ''
              gelbrichAmbiguitySet (M2 n) ρ μHat SHat)) ∧
          (∀ QStar ∈ gelbrichAmbiguitySet (M2 n) ρ μHat SHat,
            meanVarianceRisk β QStar (fun ξ ↦ -⟪w, ξ⟫) =
              sSup ((fun Q ↦ meanVarianceRisk β Q (fun ξ ↦ -⟪w, ξ⟫)) ''
                gelbrichAmbiguitySet (M2 n) ρ μHat SHat) →
            ∫ x, x ∂QStar = μStar ∧ TauCeti.covMatrix QStar = SStar)) := by
  have hsup_eq := worstCaseRisk_meanVariance_gelbrich_eq_supportFunU_M2 ρ β μHat SHat w
  have hstd_M2 : multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1 ∈ M2 n :=
    (isStableAmbiguitySet_gaussianAmbiguitySet n).subset_M2 ⟨0, 1, Matrix.PosSemidef.one, rfl⟩
  have hstd_pd :
      (TauCeti.covMatrix (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1)).PosDef := by
    rw [TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one]
    exact Matrix.PosDef.one
  obtain ⟨huniq, hprop⟩ :=
    worstCaseMoments_meanVariance_gelbrich_of_structural (isStructuralAmbiguitySet_M2 n)
      hstd_M2 hstd_pd hρ hβ μHat hSHat hw
  obtain ⟨Q₀, hQ₀_mem, hQ₀_att⟩ :=
    exists_worstCaseDist_meanVariance_gelbrich_gaussian (β := β) hρ.le μHat hSHat w
  have hQ₀_M2 : Q₀ ∈ gelbrichAmbiguitySet (M2 n) ρ μHat SHat :=
    ⟨(isStableAmbiguitySet_gaussianAmbiguitySet n).subset_M2 hQ₀_mem.1, hQ₀_mem.2⟩
  have hQ₀_att' : meanVarianceRisk β Q₀ (fun ξ ↦ -⟪w, ξ⟫) =
      sSup ((fun Q ↦ meanVarianceRisk β Q (fun ξ ↦ -⟪w, ξ⟫)) ''
        gelbrichAmbiguitySet (M2 n) ρ μHat SHat) := by
    rw [hQ₀_att, worstCaseRisk_meanVariance_gelbrich_eq_supportFunU_gaussian, hsup_eq]
  exact ⟨huniq, fun γStar hγ_gt hfoc ↦ ⟨⟨Q₀, hQ₀_M2, hQ₀_att'⟩, (hprop γStar hγ_gt hfoc).2⟩⟩

end WorstCaseMomentsMeanVar

end Papers.arxiv_2112_09959

end
