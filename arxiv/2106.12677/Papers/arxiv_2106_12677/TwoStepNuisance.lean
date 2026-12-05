module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Judith J. Lok, Department of Mathematics,
   Statistics, Boston University, "Optimal estimation of coarse structural nested mean models
   with application to initiating ART in HIV infected patients", arXiv:2106.12677,
   https://arxiv.org/abs/2106.12677. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_12677.OptimalityCriterion

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Two-Step Plug-In Nuisance Estimation and Working Covariance Remark

Formalization under standard Lean axioms of §6.4 (`Theorem \ref{prelest}` and working-covariance
invariance remark) and Web-Appendix A (`Proof of Theorem \ref{m-prelest}`) of Judith J. Lok,
*Optimal estimation of coarse structural nested mean models with application to initiating ART in
HIV infected patients* (`arXiv:2106.12677`).

## Main declarations

* `stackVec4`, `simultaneous_stackVec4_eq_zero_iff`, `sndCLM`,
  `estFnGStarModel_ae_eq_estFnGStar_of_isCorrectOutcomeModel`,
  `hasFDerivAt_integral_estFnGStarModel_psi2_zero`,
  `hasFDerivAt_integral_estFnGStarModel_xi_zero`,
  `hasFDerivAt_integral_estFnGStarModel_theta_zero`, `hasFDerivAt_stackVec4_fromBlocks_diag`,
  `sandwichVar_fromBlocks_diag_toBlocks₁₁`, `joint_diag_stackVec_asymptotic_normal`,
  `theorem_prelest_asymptotic_normal`.
* `workingCov_DR_unbiased_and_asymptotic_normal`, `identityWorkingCov_weight_eq`,
  `identityWorkingCov_DR_asymptotic_normal`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal ProbabilityTheory InnerProductSpace Topology Matrix

namespace Papers.arxiv_2106_12677

/-! ### 1. Two-Step Plug-In Nuisance Estimation and Working Covariance Remark -/

section PreliminaryNuisance

section Stack4Algebra

variable {I₁ I₂ I₃ I₄ : Type*}

/-- Direct-sum concatenation of four Euclidean vectors as a nested 2-block stack `(1, (2, 3, 4))`
for stacked estimating equations. -/
def stackVec4 (x : EuclideanSpace ℝ I₁) (y : EuclideanSpace ℝ I₂)
    (z : EuclideanSpace ℝ I₃) (w : EuclideanSpace ℝ I₄) :
    EuclideanSpace ℝ (I₁ ⊕ (I₂ ⊕ (I₃ ⊕ I₄))) := stackVec x (stackVec y (stackVec z w))
lemma stackVec4_def (x : EuclideanSpace ℝ I₁) (y : EuclideanSpace ℝ I₂)
    (z : EuclideanSpace ℝ I₃) (w : EuclideanSpace ℝ I₄) :
    stackVec4 x y z w = stackVec x (stackVec y (stackVec z w)) := rfl
@[simp] lemma stackVec4_apply_1 (x : EuclideanSpace ℝ I₁) (y : EuclideanSpace ℝ I₂)
    (z : EuclideanSpace ℝ I₃) (w : EuclideanSpace ℝ I₄) (i : I₁) :
    stackVec4 x y z w (Sum.inl i) = x i := rfl
@[simp] lemma stackVec4_apply_2 (x : EuclideanSpace ℝ I₁) (y : EuclideanSpace ℝ I₂)
    (z : EuclideanSpace ℝ I₃) (w : EuclideanSpace ℝ I₄) (j : I₂) :
    stackVec4 x y z w (Sum.inr (Sum.inl j)) = y j := rfl
@[simp] lemma stackVec4_apply_3 (x : EuclideanSpace ℝ I₁) (y : EuclideanSpace ℝ I₂)
    (z : EuclideanSpace ℝ I₃) (w : EuclideanSpace ℝ I₄) (k : I₃) :
    stackVec4 x y z w (Sum.inr (Sum.inr (Sum.inl k))) = z k := rfl
@[simp] lemma stackVec4_apply_4 (x : EuclideanSpace ℝ I₁) (y : EuclideanSpace ℝ I₂)
    (z : EuclideanSpace ℝ I₃) (w : EuclideanSpace ℝ I₄) (l : I₄) :
    stackVec4 x y z w (Sum.inr (Sum.inr (Sum.inr l))) = w l := rfl

lemma stackVec_eq_zero_iff (x : EuclideanSpace ℝ I₁) (y : EuclideanSpace ℝ I₂) :
    stackVec x y = 0 ↔ x = 0 ∧ y = 0 := by
  refine ⟨fun h ↦ ⟨PiLp.ext fun i ↦ ?_, PiLp.ext fun j ↦ ?_⟩, fun ⟨hx, hy⟩ ↦ ?_⟩
  · simpa using congrArg (fun v : EuclideanSpace ℝ (I₁ ⊕ I₂) ↦ v (Sum.inl i)) h
  · simpa using congrArg (fun v : EuclideanSpace ℝ (I₁ ⊕ I₂) ↦ v (Sum.inr j)) h
  · subst hx hy; apply PiLp.ext; rintro (i | j) <;> simp
lemma stackVec4_eq_zero_iff (x : EuclideanSpace ℝ I₁) (y : EuclideanSpace ℝ I₂)
    (z : EuclideanSpace ℝ I₃) (w : EuclideanSpace ℝ I₄) :
    stackVec4 x y z w = 0 ↔ x = 0 ∧ y = 0 ∧ z = 0 ∧ w = 0 := by
  simp only [stackVec4_def, stackVec_eq_zero_iff]

/-- Simultaneous zero equivalence: solving the 4-block stacked estimating equations simultaneously
produces the exact same solution `(ψ, ψ₂, ξ, θ)` as solving `G̃(ψ₂) = 0`, plugging `ψ₂` into
`J(ξ, ψ₂) = 0`, solving `U(θ) = 0`, and plugging `(ψ₂, ξ, θ)` into `G^*(ψ, θ, q_{ψ₂,ξ}) = 0`. -/
theorem simultaneous_stackVec4_eq_zero_iff {E₁ E₂ E₃ E₄ : Type*}
    (G₁ : E₁ → E₂ → E₃ → E₄ → EuclideanSpace ℝ I₁) (G₂ : E₂ → EuclideanSpace ℝ I₂)
    (G₃ : E₃ → E₂ → EuclideanSpace ℝ I₃) (G₄ : E₄ → EuclideanSpace ℝ I₄)
    (ψ : E₁) (ψ₂ : E₂) (ξ : E₃) (θ : E₄) :
    stackVec4 (G₁ ψ ψ₂ ξ θ) (G₂ ψ₂) (G₃ ξ ψ₂) (G₄ θ) = 0 ↔
      G₂ ψ₂ = 0 ∧ G₃ ξ ψ₂ = 0 ∧ G₄ θ = 0 ∧ G₁ ψ ψ₂ ξ θ = 0 := by
  rw [stackVec4_eq_zero_iff]; tauto

lemma sandwichVar_fromBlocks_diag_toBlocks₁₁ [Fintype I₁] [DecidableEq I₁] [Fintype I₂]
    [DecidableEq I₂] (D₁₁ : Matrix I₁ I₁ ℝ) (D₂₂ : Matrix I₂ I₂ ℝ) (S₁₁ : Matrix I₁ I₁ ℝ)
    (S₁₂ : Matrix I₁ I₂ ℝ) (S₂₁ : Matrix I₂ I₁ ℝ) (S₂₂ : Matrix I₂ I₂ ℝ)
    (hD : IsUnit D₁₁ ↔ IsUnit D₂₂) :
    (sandwichVar (Matrix.fromBlocks D₁₁ 0 0 D₂₂)
      (Matrix.fromBlocks S₁₁ S₁₂ S₂₁ S₂₂)).toBlocks₁₁ = sandwichVar D₁₁ S₁₁ := by
  rw [sandwichVar_fromBlocks_zero₂₁_toBlocks₁₁ D₁₁ 0 D₂₂ S₁₁ S₁₂ S₂₁ S₂₂ hD]
  simp [sandwichVar_def]

end Stack4Algebra

section StackCLMs

/-- Continuous linear projection onto the second factor of `EuclideanSpace ℝ (J₁ ⊕ J₂)`. -/
def sndCLM (J₁ J₂ : Type*) [Fintype J₁] [Fintype J₂] :
    EuclideanSpace ℝ (J₁ ⊕ J₂) →L[ℝ] EuclideanSpace ℝ J₂ :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ WithLp.toLp 2 fun j ↦ z (Sum.inr j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl } 1 fun z ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]; simp only [Real.norm_eq_abs, sq_abs]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
@[simp] lemma sndCLM_apply (J₁ J₂ : Type*) [Fintype J₁] [Fintype J₂]
    (z : EuclideanSpace ℝ (J₁ ⊕ J₂)) (j : J₂) : sndCLM J₁ J₂ z j = z (Sum.inr j) := rfl

private def inlCLM (J₁ J₂ : Type*) [Fintype J₁] [Fintype J₂] :
    EuclideanSpace ℝ J₁ →L[ℝ] EuclideanSpace ℝ (J₁ ⊕ J₂) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ stackVec x 0
      map_add' := fun _ _ ↦ by apply PiLp.ext; rintro (i | j) <;> simp
      map_smul' := fun _ _ ↦ by apply PiLp.ext; rintro (i | j) <;> simp } 1 fun x ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]; simp

private def inrCLM (J₁ J₂ : Type*) [Fintype J₁] [Fintype J₂] :
    EuclideanSpace ℝ J₂ →L[ℝ] EuclideanSpace ℝ (J₁ ⊕ J₂) :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ stackVec 0 y
      map_add' := fun _ _ ↦ by apply PiLp.ext; rintro (i | j) <;> simp
      map_smul' := fun _ _ ↦ by apply PiLp.ext; rintro (i | j) <;> simp } 1 fun y ↦ by
    rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type]; simp

end StackCLMs

section ExpectedDerivativesAndPrelest

variable {K p : ℕ} {Ω Cov : Type*} [MeasurableSpace Ω] [MeasurableSpace Cov]
  (sys : CoarseSNMMProcess K Ω Cov)

lemma estFnGStarModel_ae_eq_estFnGStar_of_isCorrectOutcomeModel {P : Measure Ω}
    {γ : SNMMParamFn p Cov} {pMod : PropensityFn Cov}
    {eMod : OutcomeModelFn Cov} {q : WeightFn p Cov} {ψStar : EuclideanSpace ℝ (Fin p)}
    (heMod : IsCorrectOutcomeModel sys P γ eMod ψStar) :
    estFnGStarModel sys γ pMod eMod q ψStar =ᵐ[P] estFnGStar sys P γ pMod q ψStar := by
  have heq_term : ∀ m ∈ Finset.range (K + 1), ∀ k ∈ Finset.Icc (m + 1) (K + 1),
      ∀ᵐ ω ∂P, (sys.overlineAZero m).indicator (fun ω' ↦ ((mimickingHParam sys γ ψStar k ω' -
        eMod m k (sys.histL m ω')) * (boolInd (sys.A m ω') - pMod m (sys.histL m ω'))) •
        q m k (sys.histL m ω')) ω =
      (sys.overlineAZero m).indicator (fun ω' ↦ ((mimickingHParam sys γ ψStar k ω' -
        outcomeCondExpFn sys P γ ψStar m k (sys.histL m ω')) * (boolInd (sys.A m ω') -
        pMod m (sys.histL m ω'))) • q m k (sys.histL m ω')) ω := fun m hm k hk ↦ by
    have hae := (ae_eq_restrict_iff_indicator_ae_eq (measurableSet_overlineAZero sys m)).mp
      (heMod m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) k
        (Finset.mem_Icc.mp hk).1 (Finset.mem_Icc.mp hk).2)
    filter_upwards [hae] with ω hω; by_cases hmem : ω ∈ sys.overlineAZero m
    · simp only [Set.indicator_of_mem hmem] at hω ⊢; rw [hω, outcomeCondExpFn_apply]
    · simp [Set.indicator_of_notMem hmem]
  filter_upwards [ae_all_finset (Finset.range (K + 1)) fun m hm ↦
    ae_all_finset (Finset.Icc (m + 1) (K + 1)) (heq_term m hm)] with ω hall
  classical
  rw [estFnGStar_def, estFnGStarModel_def, estFnGStarModel_def]
  refine Finset.sum_congr rfl fun m hm ↦ Finset.sum_congr rfl fun k hk ↦ ?_
  by_cases hmem : ω ∈ sys.overlineAZero m
  · simpa [Set.indicator_of_mem hmem, hmem] using hall m hm k hk
  · simp [hmem]

/-- Derivative of `ψ₂ ↦ E[G^*(ψ_*, ψ₂, ξ_*, θ_*)]` at `ψ₂_*` is `0` under correct propensity
specification `pModFamily θ_*`. -/
theorem hasFDerivAt_integral_estFnGStarModel_psi2_zero [StandardBorelSpace Ω] {P₂ : Type*}
    [NormedAddCommGroup P₂] [NormedSpace ℝ P₂] {P : Measure Ω} [IsFiniteMeasure P]
    {γ : SNMMParamFn p Cov} (pMod : PropensityFn Cov) (eModFamily : P₂ → OutcomeModelFn Cov)
    (qFamily : P₂ → WeightFn p Cov) {ψStar : EuclideanSpace ℝ (Fin p)} (ψ₂Star : P₂)
    (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P γ ψStar) (hpMod : IsCorrectPropensityModel sys P pMod)
    (hp_meas : ∀ m ≤ K, Measurable (pMod m))
    (hp_bdd : ∀ m ≤ K, ∃ Cp : ℝ, ∀ u, |pMod m u| ≤ Cp)
    (he_meas : ∀ ψ₂, ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (eModFamily ψ₂ m k))
    (he_int : ∀ ψ₂, ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      Integrable (fun ω ↦ eModFamily ψ₂ m k (sys.histL m ω)) (P.restrict (sys.overlineAZero m)))
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hq_meas : ∀ ψ₂, ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (qFamily ψ₂ m k))
    (hq_bdd : ∀ ψ₂, ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ u, ‖qFamily ψ₂ m k u‖ ≤ C)
    (hY0_int : ∀ k ≤ K + 1, Integrable (sys.Y0 k) P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_int : ∀ k ≤ K + 1, Integrable (mimickingHParam sys γ ψStar k) P) :
    HasFDerivAt (fun ψ₂ ↦ ∫ ω, estFnGStarModel sys γ pMod (eModFamily ψ₂) (qFamily ψ₂)
        ψStar ω ∂P) (0 : P₂ →L[ℝ] EuclideanSpace ℝ (Fin p)) ψ₂Star := by
  have hzero : (fun ψ₂ ↦ ∫ ω, estFnGStarModel sys γ pMod (eModFamily ψ₂)
      (qFamily ψ₂) ψStar ω ∂P) = fun _ ↦ 0 := funext fun ψ₂ ↦
    theorem_DR_unbiased sys hcons hnuc hmod (Or.inl hpMod) hp_meas hp_bdd
      (he_meas ψ₂) (he_int ψ₂) hγ_meas (hq_meas ψ₂) (hq_bdd ψ₂) hY0_int hYm_int hH_int
  rw [hzero]; exact hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin p)) ψ₂Star

/-- Derivative of `ξ ↦ E[G^*(ψ_*, ψ₂, ξ, θ_*)]` at `ξ_*` is `0` under correct propensity
specification `pModFamily θ_*`. -/
theorem hasFDerivAt_integral_estFnGStarModel_xi_zero [StandardBorelSpace Ω] {Ξ : Type*}
    [NormedAddCommGroup Ξ] [NormedSpace ℝ Ξ] {P : Measure Ω} [IsFiniteMeasure P]
    {γ : SNMMParamFn p Cov} (pMod : PropensityFn Cov) (eModFamily : Ξ → OutcomeModelFn Cov)
    (qFamily : Ξ → WeightFn p Cov) {ψStar : EuclideanSpace ℝ (Fin p)} (ξStar : Ξ)
    (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P γ ψStar) (hpMod : IsCorrectPropensityModel sys P pMod)
    (hp_meas : ∀ m ≤ K, Measurable (pMod m))
    (hp_bdd : ∀ m ≤ K, ∃ Cp : ℝ, ∀ u, |pMod m u| ≤ Cp)
    (he_meas : ∀ ξ, ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (eModFamily ξ m k))
    (he_int : ∀ ξ, ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      Integrable (fun ω ↦ eModFamily ξ m k (sys.histL m ω)) (P.restrict (sys.overlineAZero m)))
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hq_meas : ∀ ξ, ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (qFamily ξ m k))
    (hq_bdd : ∀ ξ, ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ u, ‖qFamily ξ m k u‖ ≤ C)
    (hY0_int : ∀ k ≤ K + 1, Integrable (sys.Y0 k) P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_int : ∀ k ≤ K + 1, Integrable (mimickingHParam sys γ ψStar k) P) :
    HasFDerivAt (fun ξ ↦ ∫ ω, estFnGStarModel sys γ pMod (eModFamily ξ) (qFamily ξ)
        ψStar ω ∂P) (0 : Ξ →L[ℝ] EuclideanSpace ℝ (Fin p)) ξStar :=
  hasFDerivAt_integral_estFnGStarModel_psi2_zero sys pMod eModFamily qFamily ξStar
    hcons hnuc hmod hpMod hp_meas hp_bdd he_meas he_int hγ_meas hq_meas hq_bdd
    hY0_int hYm_int hH_int

/-- Derivative of `θ ↦ E[G^*(ψ_*, ψ₂_*, ξ_*, θ)]` at `θ_*` is `0` when the outcome model
`eMod` is correctly specified. -/
theorem hasFDerivAt_integral_estFnGStarModel_theta_zero [StandardBorelSpace Ω] {Θ : Type*}
    [NormedAddCommGroup Θ] [NormedSpace ℝ Θ] {P : Measure Ω} [IsFiniteMeasure P]
    {γ : SNMMParamFn p Cov} (pModFamily : Θ → PropensityFn Cov) (eMod : OutcomeModelFn Cov)
    (q : WeightFn p Cov) {ψStar : EuclideanSpace ℝ (Fin p)} (θStar : Θ)
    (hcons : IsConsistent sys) (hnuc : IsNoUnmeasuredConfounding sys P)
    (hmod : IsCorrectSNMMModel sys P γ ψStar) (heMod : IsCorrectOutcomeModel sys P γ eMod ψStar)
    (hp_meas : ∀ θ, ∀ m ≤ K, Measurable (pModFamily θ m))
    (hp_bdd : ∀ θ, ∀ m ≤ K, ∃ Cp : ℝ, ∀ u, |pModFamily θ m u| ≤ Cp)
    (he_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (eMod m k))
    (he_int : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      Integrable (fun ω ↦ eMod m k (sys.histL m ω)) (P.restrict (sys.overlineAZero m)))
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (q m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ u, ‖q m k u‖ ≤ C)
    (hY0_int : ∀ k ≤ K + 1, Integrable (sys.Y0 k) P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_int : ∀ k ≤ K + 1, Integrable (mimickingHParam sys γ ψStar k) P) :
    HasFDerivAt (fun θ ↦ ∫ ω, estFnGStarModel sys γ (pModFamily θ) eMod q ψStar ω ∂P)
      (0 : Θ →L[ℝ] EuclideanSpace ℝ (Fin p)) θStar := by
  have hzero : (fun θ ↦ ∫ ω, estFnGStarModel sys γ (pModFamily θ) eMod q ψStar ω ∂P) =
      fun _ ↦ 0 := funext fun θ ↦ theorem_DR_unbiased sys hcons hnuc hmod (Or.inr heMod)
    (hp_meas θ) (hp_bdd θ) he_meas he_int hγ_meas hq_meas hq_bdd hY0_int hYm_int hH_int
  rw [hzero]; exact hasFDerivAt_const (0 : EuclideanSpace ℝ (Fin p)) θStar

omit [MeasurableSpace Cov] sys in
/-- Combines full differentiability of `Φ` with its blockwise partial derivatives (`D_ψ` in `ψ`
and `0` in `(ψ₂, ξ, θ)`) and `HasFDerivAt Φ_nuis D_nuis` to prove the block-diagonal Fréchet
derivative `Matrix.fromBlocks D_ψ 0 0 D_nuis` for the 4-block stacked estimating function. -/
theorem hasFDerivAt_stackVec4_fromBlocks_diag {p₁ p₂ dΞ qDim : ℕ}
    {Φ : EuclideanSpace ℝ (Stack4Idx p₁ p₂ dΞ qDim) → EuclideanSpace ℝ (Fin p₁)}
    {Φ_nuis : EuclideanSpace ℝ (NuisIdx3 p₂ dΞ qDim) → EuclideanSpace ℝ (NuisIdx3 p₂ dΞ qDim)}
    {ψStar : EuclideanSpace ℝ (Fin p₁)} {ψ₂Star : EuclideanSpace ℝ (Fin p₂)}
    {ξStar : EuclideanSpace ℝ (Fin dΞ)} {θStar : EuclideanSpace ℝ (Fin qDim)}
    {Dψ : Matrix (Fin p₁) (Fin p₁) ℝ}
    {Dnuis : Matrix (NuisIdx3 p₂ dΞ qDim) (NuisIdx3 p₂ dΞ qDim) ℝ}
    {Ltop : EuclideanSpace ℝ (Stack4Idx p₁ p₂ dΞ qDim) →L[ℝ] EuclideanSpace ℝ (Fin p₁)}
    (hΦ : HasFDerivAt Φ Ltop (stackVec4 ψStar ψ₂Star ξStar θStar))
    (hΦ_psi : HasFDerivAt (fun ψ ↦ Φ (stackVec4 ψ ψ₂Star ξStar θStar))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) Dψ) ψStar)
    (hΦ_psi2 : HasFDerivAt (fun ψ₂ ↦ Φ (stackVec4 ψStar ψ₂ ξStar θStar))
      (0 : EuclideanSpace ℝ (Fin p₂) →L[ℝ] EuclideanSpace ℝ (Fin p₁)) ψ₂Star)
    (hΦ_xi : HasFDerivAt (fun ξ ↦ Φ (stackVec4 ψStar ψ₂Star ξ θStar))
      (0 : EuclideanSpace ℝ (Fin dΞ) →L[ℝ] EuclideanSpace ℝ (Fin p₁)) ξStar)
    (hΦ_theta : HasFDerivAt (fun θ ↦ Φ (stackVec4 ψStar ψ₂Star ξStar θ))
      (0 : EuclideanSpace ℝ (Fin qDim) →L[ℝ] EuclideanSpace ℝ (Fin p₁)) θStar)
    (hΦ_nuis : HasFDerivAt Φ_nuis (Matrix.toEuclideanCLM (𝕜 := ℝ) Dnuis)
      (stackVec ψ₂Star (stackVec ξStar θStar))) :
    HasFDerivAt (fun z ↦ stackVec (Φ z) (Φ_nuis (sndCLM (Fin p₁) (NuisIdx3 p₂ dΞ qDim) z)))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.fromBlocks Dψ 0 0 Dnuis))
      (stackVec4 ψStar ψ₂Star ξStar θStar) := by
  let I₂₃₄ := NuisIdx3 p₂ dΞ qDim; let I₃₄ := Fin dΞ ⊕ Fin qDim
  let e1 : EuclideanSpace ℝ (Fin p₁) →L[ℝ] EuclideanSpace ℝ (Fin p₁ ⊕ I₂₃₄) := inlCLM _ _
  let e2 : EuclideanSpace ℝ (Fin p₂) →L[ℝ] EuclideanSpace ℝ (Fin p₁ ⊕ I₂₃₄) :=
    (inrCLM _ _).comp (inlCLM _ _)
  let e3 : EuclideanSpace ℝ (Fin dΞ) →L[ℝ] EuclideanSpace ℝ (Fin p₁ ⊕ I₂₃₄) :=
    (inrCLM _ _).comp ((inrCLM _ _).comp (inlCLM _ _))
  let e4 : EuclideanSpace ℝ (Fin qDim) →L[ℝ] EuclideanSpace ℝ (Fin p₁ ⊕ I₂₃₄) :=
    (inrCLM _ _).comp ((inrCLM _ _).comp (inrCLM _ _))
  have hsplit : ∀ a b c d, stackVec4 a b c d = e1 a + e2 b + e3 c + e4 d := fun a b c d ↦ by
    apply PiLp.ext; rintro (i | (j | (k | l))) <;> simp [e1, e2, e3, e4, inlCLM, inrCLM]
  have h1 := (hΦ.comp ψStar (by
    rw [show (fun ψ ↦ stackVec4 ψ ψ₂Star ξStar θStar) = fun ψ ↦
      e1 ψ + (e2 ψ₂Star + e3 ξStar + e4 θStar) from funext fun _ ↦ by rw [hsplit]; abel]
    exact e1.hasFDerivAt.add_const _)).unique hΦ_psi
  have h2 := (hΦ.comp ψ₂Star (by
    rw [show (fun ψ₂ ↦ stackVec4 ψStar ψ₂ ξStar θStar) = fun ψ₂ ↦
      e2 ψ₂ + (e1 ψStar + e3 ξStar + e4 θStar) from funext fun _ ↦ by rw [hsplit]; abel]
    exact e2.hasFDerivAt.add_const _)).unique hΦ_psi2
  have h3 := (hΦ.comp ξStar (by
    rw [show (fun ξ ↦ stackVec4 ψStar ψ₂Star ξ θStar) = fun ξ ↦
      e3 ξ + (e1 ψStar + e2 ψ₂Star + e4 θStar) from funext fun _ ↦ by rw [hsplit]; abel]
    exact e3.hasFDerivAt.add_const _)).unique hΦ_xi
  have h4 := (hΦ.comp θStar (by
    change HasFDerivAt (fun θ ↦ stackVec4 ψStar ψ₂Star ξStar θ) _ θStar
    rw [show (fun θ ↦ stackVec4 ψStar ψ₂Star ξStar θ) = fun θ ↦
      e4 θ + (e1 ψStar + e2 ψ₂Star + e3 ξStar) from funext fun _ ↦ by rw [hsplit]; abel]
    exact e4.hasFDerivAt.add_const _)).unique hΦ_theta
  have hL_eq : Ltop = (Matrix.toEuclideanCLM (𝕜 := ℝ) Dψ).comp (fstCLM (Fin p₁) I₂₃₄) := by
    ext z i; have hde : z = e1 (fstCLM (Fin p₁) I₂₃₄ z) +
        e2 (fstCLM (Fin p₂) I₃₄ (sndCLM (Fin p₁) I₂₃₄ z)) +
        e3 (fstCLM (Fin dΞ) (Fin qDim) (sndCLM (Fin p₂) I₃₄ (sndCLM (Fin p₁) I₂₃₄ z))) +
        e4 (sndCLM (Fin dΞ) (Fin qDim) (sndCLM (Fin p₂) I₃₄ (sndCLM (Fin p₁) I₂₃₄ z))) := by
      apply PiLp.ext; rintro (a | (b | (c | d))) <;> simp [e1, e2, e3, e4, inlCLM, inrCLM]
    have h1' (a) : Ltop (e1 a) = Matrix.toEuclideanCLM (𝕜 := ℝ) Dψ a := DFunLike.congr_fun h1 a
    have h2' (b) : Ltop (e2 b) = 0 := DFunLike.congr_fun h2 b
    have h3' (c) : Ltop (e3 c) = 0 := DFunLike.congr_fun h3 c
    have h4' (d) : Ltop (e4 d) = 0 := DFunLike.congr_fun h4 d
    conv_lhs => rw [hde]
    simp only [map_add, h1', h2', h3', h4', add_zero]; rfl
  rw [show (fun z ↦ stackVec (Φ z) (Φ_nuis (sndCLM (Fin p₁) I₂₃₄ z))) = fun z ↦
    inlCLM (Fin p₁) I₂₃₄ (Φ z) + inrCLM (Fin p₁) I₂₃₄ (Φ_nuis (sndCLM (Fin p₁) I₂₃₄ z)) from
    funext fun _ ↦ PiLp.ext fun idx ↦ by rcases idx with _ | _ <;> simp [inlCLM, inrCLM]]
  refine (((inlCLM (Fin p₁) I₂₃₄).hasFDerivAt.comp _ (hL_eq ▸ hΦ)).add
    ((inrCLM (Fin p₁) I₂₃₄).hasFDerivAt.comp _ (hΦ_nuis.comp (stackVec4 ψStar ψ₂Star ξStar θStar)
      (sndCLM (Fin p₁) I₂₃₄).hasFDerivAt))).congr_fderiv ?_
  apply ContinuousLinearMap.ext fun z ↦ PiLp.ext fun idx ↦ ?_
  change (inlCLM (Fin p₁) I₂₃₄ (Matrix.toEuclideanCLM (𝕜 := ℝ) Dψ (fstCLM (Fin p₁) I₂₃₄ z)) +
      inrCLM (Fin p₁) I₂₃₄ (Matrix.toEuclideanCLM (𝕜 := ℝ) Dnuis (sndCLM (Fin p₁) I₂₃₄ z))).ofLp
      idx = (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.fromBlocks Dψ 0 0 Dnuis) z).ofLp idx
  rw [WithLp.ofLp_add, Matrix.ofLp_toEuclideanCLM, Matrix.fromBlocks_mulVec]
  rcases idx with i | j <;> simp [inlCLM, inrCLM, Matrix.ofLp_toEuclideanCLM,
    show (z.ofLp ∘ Sum.inl) = (fstCLM (Fin p₁) I₂₃₄ z).ofLp from rfl,
    show (z.ofLp ∘ Sum.inr) = (sndCLM (Fin p₁) I₂₃₄ z).ofLp from rfl]

omit [MeasurableSpace Cov] sys in
/-- Block-diagonal asymptotic Gaussian normality for joint Z-estimators without requiring zero
cross-covariance between the parameter block `G` and nuisance block `S`. -/
theorem joint_diag_stackVec_asymptotic_normal {I₁ I₂ : Type*} [Fintype I₁] [DecidableEq I₁]
    [Fintype I₂] [DecidableEq I₂] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Ω → EuclideanSpace ℝ I₁} {S : Ω → EuclideanSpace ℝ I₂} {ψStar : EuclideanSpace ℝ I₁}
    {ηStar : EuclideanSpace ℝ I₂} {Dψψ : Matrix I₁ I₁ ℝ} {Dηη : Matrix I₂ I₂ ℝ}
    (hDψψ : IsUnit Dψψ.det) (hDηη : IsUnit Dηη.det) (hG_lp : MemLp G 2 P) (hS_lp : MemLp S 2 P)
    (hG0 : ∫ ω, G ω ∂P = 0) (hS0 : ∫ ω, S ω ∂P = 0) {ι Ω' ΩG : Type*} {Ωn : ι → Type*}
    [∀ i, MeasurableSpace (Ωn i)] {Pn : (i : ι) → Measure (Ωn i)}
    [∀ i, IsProbabilityMeasure (Pn i)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [MeasurableSpace ΩG] {PG : Measure ΩG} [IsProbabilityMeasure PG]
    {l : Filter ι} [l.IsCountablyGenerated] {r : ι → ℝ}
    {Ψ : EuclideanSpace ℝ (I₁ ⊕ I₂) → EuclideanSpace ℝ (I₁ ⊕ I₂)}
    {Ψ_est : (i : ι) → Ωn i → EuclideanSpace ℝ (I₁ ⊕ I₂) → EuclideanSpace ℝ (I₁ ⊕ I₂)}
    {ψ_hat : (i : ι) → Ωn i → EuclideanSpace ℝ I₁} {η_hat : (i : ι) → Ωn i → EuclideanSpace ℝ I₂}
    {Z : Ω' → EuclideanSpace ℝ (I₁ ⊕ I₂)} {W : ΩG → EuclideanSpace ℝ (I₁ ⊕ I₂)}
    (hr : Tendsto r l atTop) (hΨ0 : Ψ (stackVec ψStar ηStar) = 0)
    (hΨ_deriv : HasFDerivAt Ψ (Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.fromBlocks Dψψ 0 0 Dηη))
      (stackVec ψStar ηStar))
    (hjoint_meas : ∀ i, AEMeasurable (fun ω ↦ stackVec (ψ_hat i ω) (η_hat i ω)) (Pn i))
    (hjoint_cons : ∀ ε > 0, Tendsto (fun i ↦ (Pn i).real
      {ω | ε ≤ ‖stackVec (ψ_hat i ω) (η_hat i ω) - stackVec ψStar ηStar‖}) l (𝓝 0))
    (hZ_approx : ∀ ε > 0, Tendsto (fun i ↦ (Pn i).real
      {ω | ε ≤ ‖r i • Ψ_est i ω (stackVec (ψ_hat i ω) (η_hat i ω))‖}) l (𝓝 0))
    (heq : ∀ ε > 0, Tendsto (fun i ↦ (Pn i).real
      {ω | ε * ((r i)⁻¹ + ‖stackVec (ψ_hat i ω) (η_hat i ω) - stackVec ψStar ηStar‖) ≤
        ‖(Ψ_est i ω (stackVec (ψ_hat i ω) (η_hat i ω)) - Ψ (stackVec (ψ_hat i ω) (η_hat i ω))) -
          (Ψ_est i ω (stackVec ψStar ηStar) - Ψ (stackVec ψStar ηStar))‖}) l (𝓝 0))
    (hCLT : TendstoInDistribution (fun i ω ↦ r i • Ψ_est i ω (stackVec ψStar ηStar)) l Z Pn P')
    (hZ : HasLaw Z (multivariateGaussian 0 (estFnCovMatrix P (fun ω ↦ stackVec (G ω) (S ω)))) P')
    (hW : HasLaw W (multivariateGaussian 0 (sandwichVar (Matrix.fromBlocks Dψψ 0 0 Dηη)
      (estFnCovMatrix P (fun ω ↦ stackVec (G ω) (S ω))))) PG) :
    TendstoInDistribution (fun i ω ↦ r i • (ψ_hat i ω - ψStar)) l
      (fun ω ↦ fstCLM I₁ I₂ (W ω)) Pn PG ∧
    HasLaw (fun ω ↦ fstCLM I₁ I₂ (W ω))
      (multivariateGaussian 0 (sandwichVar Dψψ (estFnCovMatrix P G))) PG := by
  have hjoint_lp : MemLp (fun ω ↦ stackVec (G ω) (S ω)) 2 P := by
    rw [memLp_piLp_iff]; rintro (i | j) <;> simpa using memLp_coord (by assumption) _
  have hjoint_int0 : ∫ ω, stackVec (G ω) (S ω) ∂P = 0 := by
    apply PiLp.ext; rintro (i | j)
    · have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inl i : I₁ ⊕ I₂)).integral_comp_comm
        (hjoint_lp.integrable one_le_two)
      have h2 := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm (hG_lp.integrable one_le_two)
      change ∫ ω, stackVec (G ω) (S ω) (Sum.inl i) ∂P =
        (∫ ω, stackVec (G ω) (S ω) ∂P) (Sum.inl i) at h1
      change ∫ ω, G ω i ∂P = (∫ ω, G ω ∂P) i at h2
      rw [← h1]; simp only [stackVec_apply_inl]; rw [h2, hG0]; rfl
    · have h1 := (EuclideanSpace.proj (𝕜 := ℝ) (Sum.inr j : I₁ ⊕ I₂)).integral_comp_comm
        (hjoint_lp.integrable one_le_two)
      have h2 := (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm (hS_lp.integrable one_le_two)
      change ∫ ω, stackVec (G ω) (S ω) (Sum.inr j) ∂P =
        (∫ ω, stackVec (G ω) (S ω) ∂P) (Sum.inr j) at h1
      change ∫ ω, S ω j ∂P = (∫ ω, S ω ∂P) j at h2
      rw [← h1]; simp only [stackVec_apply_inr]; rw [h2, hS0]; rfl
  have hS_psd : (estFnCovMatrix P (fun ω ↦ stackVec (G ω) (S ω))).PosSemidef :=
    estFnCovMatrix_eq_secondMomentMatrix hjoint_lp hjoint_int0 ▸
      posSemidef_secondMomentMatrix hjoint_lp
  have hjoint_clt := tendstoInDistribution_huber_sandwich_multivariateGaussian
    (by rw [Matrix.det_fromBlocks_zero₂₁]; exact hDψψ.mul hDηη) hS_psd hr hΨ0 hΨ_deriv
    hjoint_meas hjoint_cons hZ_approx heq hCLT hZ hW
  have hproj_eq : (fun i ω ↦ fstCLM I₁ I₂
      (r i • (stackVec (ψ_hat i ω) (η_hat i ω) - stackVec ψStar ηStar))) =
      fun i ω ↦ r i • (ψ_hat i ω - ψStar) := by ext i ω j; simp [fstCLM_apply, stackVec_apply_inl]
  have hSand_psd : (sandwichVar (Matrix.fromBlocks Dψψ 0 0 Dηη)
      (estFnCovMatrix P (fun ω ↦ stackVec (G ω) (S ω)))).PosSemidef := by
    rw [show sandwichVar (Matrix.fromBlocks Dψψ 0 0 Dηη) _ = (Matrix.fromBlocks Dψψ 0 0 Dηη)⁻¹ * _
      * (Matrix.fromBlocks Dψψ 0 0 Dηη)⁻¹ᴴ from by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, sandwichVar_def]]
    exact hS_psd.mul_mul_conjTranspose_same _
  have hD_iff : IsUnit Dψψ ↔ IsUnit Dηη := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.isUnit_iff_isUnit_det]
    exact ⟨fun _ ↦ hDηη, fun _ ↦ hDψψ⟩
  refine ⟨hproj_eq ▸ hjoint_clt.continuous_comp (fstCLM I₁ I₂).continuous,
    ⟨(fstCLM I₁ I₂).continuous.aemeasurable.comp_aemeasurable hW.1, ?_⟩⟩
  have hmapW : Measure.map (fun ω ↦ fstCLM I₁ I₂ (W ω)) PG =
      Measure.map (fstCLM I₁ I₂) (Measure.map W PG) :=
    ((fstCLM I₁ I₂).continuous.aemeasurable.map_map_of_aemeasurable hW.1).symm
  have hfst_fn : ⇑(fstCLM I₁ I₂) =
      fun x : EuclideanSpace ℝ (I₁ ⊕ I₂) ↦ WithLp.toLp 2 fun k ↦ x (Sum.inl k) := by
    ext x k; simp
  have hzero_proj : (WithLp.toLp 2 fun k : I₁ ↦ (0 : EuclideanSpace ℝ (I₁ ⊕ I₂)) (Sum.inl k)) =
      0 := by ext k; simp
  have hsub : (sandwichVar (Matrix.fromBlocks Dψψ 0 0 Dηη)
      (estFnCovMatrix P (fun ω ↦ stackVec (G ω) (S ω)))).submatrix Sum.inl Sum.inl =
      sandwichVar Dψψ (estFnCovMatrix P G) := by
    rw [estFnCovMatrix_stackVec_eq_fromBlocks hG_lp hS_lp hG0 hS0]
    exact sandwichVar_fromBlocks_diag_toBlocks₁₁ Dψψ Dηη _ _ _ _ hD_iff
  rw [hmapW, hW.2, hfst_fn,
    TauCeti.Probability.map_comp_multivariateGaussian _ hSand_psd (Sum.inl : I₁ → I₁ ⊕ I₂),
    hzero_proj, hsub]

/-- Two-step plug-in nuisance invariance: estimating `(ψ₂, ξ, θ)` jointly via Z-estimation and
plugging into the doubly-robust estimating function `estFnGStarModel` with `q_{ψ₂,ξ}` produces an
estimator `ψ_hat` with the exact same asymptotic sandwich variance as using the true oracle `qOpt`
(and known `(ψ₂_*, ξ_*, θ_*)`). -/
theorem theorem_prelest_asymptotic_normal [StandardBorelSpace Ω] {p₂ dΞ qDim : ℕ} {P : Measure Ω}
    [IsProbabilityMeasure P] {γ : SNMMParamFn p Cov}
    (pModFamily : EuclideanSpace ℝ (Fin qDim) → PropensityFn Cov)
    (eModFamily : EuclideanSpace ℝ (Fin p₂) → EuclideanSpace ℝ (Fin dΞ) → OutcomeModelFn Cov)
    (qFamily : EuclideanSpace ℝ (Fin p₂) → EuclideanSpace ℝ (Fin dΞ) → WeightFn p Cov)
    (qOpt : WeightFn p Cov) {ψStar : EuclideanSpace ℝ (Fin p)} {ψ₂Star : EuclideanSpace ℝ (Fin p₂)}
    {ξStar : EuclideanSpace ℝ (Fin dΞ)} {θStar : EuclideanSpace ℝ (Fin qDim)}
    (S_nuis : Ω → EuclideanSpace ℝ (NuisIdx3 p₂ dΞ qDim)) (Dψ : Matrix (Fin p) (Fin p) ℝ)
    (Dnuis : Matrix (NuisIdx3 p₂ dΞ qDim) (NuisIdx3 p₂ dΞ qDim) ℝ)
    (hDψ : IsUnit Dψ.det) (hDnuis : IsUnit Dnuis.det) (hcons : IsConsistent sys)
    (hnuc : IsNoUnmeasuredConfounding sys P) (hmod : IsCorrectSNMMModel sys P γ ψStar)
    (hpMod : IsCorrectPropensityModel sys P (pModFamily θStar))
    (heMod : IsCorrectOutcomeModel sys P γ (eModFamily ψ₂Star ξStar) ψStar)
    (hq_opt : qFamily ψ₂Star ξStar = qOpt) (hp_meas : ∀ θ, ∀ m ≤ K, Measurable (pModFamily θ m))
    (hp_bdd : ∀ θ, ∀ m ≤ K, ∃ Cp : ℝ, ∀ u, |pModFamily θ m u| ≤ Cp)
    (he_meas : ∀ ψ₂ ξ, ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (eModFamily ψ₂ ξ m k))
    (he_int : ∀ ψ₂ ξ, ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      Integrable (fun ω ↦ eModFamily ψ₂ ξ m k (sys.histL m ω)) (P.restrict (sys.overlineAZero m)))
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hq_meas : ∀ ψ₂ ξ, ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (qFamily ψ₂ ξ m k))
    (hq_bdd : ∀ ψ₂ ξ, ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ u, ‖qFamily ψ₂ ξ m k u‖ ≤ C)
    (hY0_int : ∀ k ≤ K + 1, Integrable (sys.Y0 k) P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_lp : ∀ k ≤ K + 1, MemLp (mimickingHParam sys γ ψStar k) 2 P)
    (hS_nuis_lp : MemLp S_nuis 2 P) (hS_nuis0 : ∫ ω, S_nuis ω ∂P = 0) {ι Ω' ΩG : Type*}
    {Ωn : ι → Type*} [∀ i, MeasurableSpace (Ωn i)] {Pn : (i : ι) → Measure (Ωn i)}
    [∀ i, IsProbabilityMeasure (Pn i)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [MeasurableSpace ΩG] {PG : Measure ΩG} [IsProbabilityMeasure PG]
    {l : Filter ι} [l.IsCountablyGenerated] {r : ι → ℝ}
    {Φ₁ : EuclideanSpace ℝ (Stack4Idx p p₂ dΞ qDim) → EuclideanSpace ℝ (Fin p)}
    {Φ_nuis : EuclideanSpace ℝ (NuisIdx3 p₂ dΞ qDim) → EuclideanSpace ℝ (NuisIdx3 p₂ dΞ qDim)}
    {Ψ_est : (i : ι) → Ωn i → EuclideanSpace ℝ (Stack4Idx p p₂ dΞ qDim) →
      EuclideanSpace ℝ (Stack4Idx p p₂ dΞ qDim)}
    {ψ_hat : (i : ι) → Ωn i → EuclideanSpace ℝ (Fin p)}
    {η_hat : (i : ι) → Ωn i → EuclideanSpace ℝ (NuisIdx3 p₂ dΞ qDim)}
    {Z : Ω' → EuclideanSpace ℝ (Stack4Idx p p₂ dΞ qDim)}
    {W : ΩG → EuclideanSpace ℝ (Stack4Idx p p₂ dΞ qDim)} (hr : Tendsto r l atTop)
    (hΦ₁_eq : Φ₁ = fun z ↦ ∫ ω, estFnGStarModel sys γ
      (pModFamily (sndCLM (Fin dΞ) (Fin qDim) (sndCLM (Fin p₂) (Fin dΞ ⊕ Fin qDim)
        (sndCLM (Fin p) (NuisIdx3 p₂ dΞ qDim) z))))
      (eModFamily (fstCLM (Fin p₂) (Fin dΞ ⊕ Fin qDim) (sndCLM (Fin p) (NuisIdx3 p₂ dΞ qDim) z))
        (fstCLM (Fin dΞ) (Fin qDim) (sndCLM (Fin p₂) (Fin dΞ ⊕ Fin qDim)
          (sndCLM (Fin p) (NuisIdx3 p₂ dΞ qDim) z))))
      (qFamily (fstCLM (Fin p₂) (Fin dΞ ⊕ Fin qDim) (sndCLM (Fin p) (NuisIdx3 p₂ dΞ qDim) z))
        (fstCLM (Fin dΞ) (Fin qDim) (sndCLM (Fin p₂) (Fin dΞ ⊕ Fin qDim)
          (sndCLM (Fin p) (NuisIdx3 p₂ dΞ qDim) z))))
      (fstCLM (Fin p) (NuisIdx3 p₂ dΞ qDim) z) ω ∂P)
    {Ltop : EuclideanSpace ℝ (Stack4Idx p p₂ dΞ qDim) →L[ℝ] EuclideanSpace ℝ (Fin p)}
    (hΦ₁_diff : HasFDerivAt Φ₁ Ltop (stackVec4 ψStar ψ₂Star ξStar θStar))
    (hΦ₁_psi : HasFDerivAt (fun ψ ↦ Φ₁ (stackVec4 ψ ψ₂Star ξStar θStar))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) Dψ) ψStar)
    (hΦ_nuis0 : Φ_nuis (stackVec ψ₂Star (stackVec ξStar θStar)) = 0)
    (hΦ_nuis_deriv : HasFDerivAt Φ_nuis (Matrix.toEuclideanCLM (𝕜 := ℝ) Dnuis)
      (stackVec ψ₂Star (stackVec ξStar θStar)))
    (hjoint_meas : ∀ i, AEMeasurable (fun ω ↦ stackVec (ψ_hat i ω) (η_hat i ω)) (Pn i))
    (hjoint_cons : ∀ ε > 0, Tendsto (fun i ↦ (Pn i).real
      {ω | ε ≤ ‖stackVec (ψ_hat i ω) (η_hat i ω) - stackVec4 ψStar ψ₂Star ξStar θStar‖}) l (𝓝 0))
    (hZ_approx : ∀ ε > 0, Tendsto (fun i ↦ (Pn i).real
      {ω | ε ≤ ‖r i • Ψ_est i ω (stackVec (ψ_hat i ω) (η_hat i ω))‖}) l (𝓝 0))
    (heq : ∀ ε > 0, Tendsto (fun i ↦ (Pn i).real
      {ω | ε * ((r i)⁻¹ + ‖stackVec (ψ_hat i ω) (η_hat i ω) -
          stackVec4 ψStar ψ₂Star ξStar θStar‖) ≤
        ‖(Ψ_est i ω (stackVec (ψ_hat i ω) (η_hat i ω)) -
            stackVec (Φ₁ (stackVec (ψ_hat i ω) (η_hat i ω))) (Φ_nuis (η_hat i ω))) -
          (Ψ_est i ω (stackVec4 ψStar ψ₂Star ξStar θStar) -
            stackVec (Φ₁ (stackVec4 ψStar ψ₂Star ξStar θStar))
              (Φ_nuis (stackVec ψ₂Star (stackVec ξStar θStar))))‖}) l (𝓝 0))
    (hCLT : TendstoInDistribution
      (fun i ω ↦ r i • Ψ_est i ω (stackVec4 ψStar ψ₂Star ξStar θStar)) l Z Pn P')
    (hZ : HasLaw Z (multivariateGaussian 0 (estFnCovMatrix P (fun ω ↦ stackVec
      (estFnGStarModel sys γ (pModFamily θStar) (eModFamily ψ₂Star ξStar) qOpt ψStar ω)
      (S_nuis ω)))) P')
    (hW : HasLaw W (multivariateGaussian 0 (sandwichVar (Matrix.fromBlocks Dψ 0 0 Dnuis)
      (estFnCovMatrix P (fun ω ↦ stackVec
        (estFnGStarModel sys γ (pModFamily θStar) (eModFamily ψ₂Star ξStar) qOpt ψStar ω)
        (S_nuis ω))))) PG) :
    TendstoInDistribution (fun i ω ↦ r i • (ψ_hat i ω - ψStar)) l
      (fun ω ↦ fstCLM (Fin p) (NuisIdx3 p₂ dΞ qDim) (W ω)) Pn PG ∧
    HasLaw (fun ω ↦ fstCLM (Fin p) (NuisIdx3 p₂ dΞ qDim) (W ω))
      (multivariateGaussian 0 (sandwichVar Dψ (estFnCovMatrix P
        (estFnGStar sys P γ (pModFamily θStar) qOpt ψStar)))) PG := by
  have hH_int := fun k hk ↦ (hH_lp k hk).integrable one_le_two
  have hsnd : ∀ a b c d, Φ₁ (stackVec4 a b c d) = ∫ ω, estFnGStarModel sys γ (pModFamily d)
      (eModFamily b c) (qFamily b c) a ω ∂P := fun a b c d ↦ by rw [hΦ₁_eq]; rfl
  have hΦ₁_psi2 : HasFDerivAt (fun ψ₂ ↦ Φ₁ (stackVec4 ψStar ψ₂ ξStar θStar))
      (0 : EuclideanSpace ℝ (Fin p₂) →L[ℝ] EuclideanSpace ℝ (Fin p)) ψ₂Star := by
    simp_rw [hsnd]; exact hasFDerivAt_integral_estFnGStarModel_psi2_zero sys (pModFamily θStar)
      (fun ψ₂ ↦ eModFamily ψ₂ ξStar) (fun ψ₂ ↦ qFamily ψ₂ ξStar) ψ₂Star hcons hnuc hmod hpMod
      (hp_meas θStar) (hp_bdd θStar) (fun ψ₂ ↦ he_meas ψ₂ ξStar) (fun ψ₂ ↦ he_int ψ₂ ξStar)
      hγ_meas (fun ψ₂ ↦ hq_meas ψ₂ ξStar) (fun ψ₂ ↦ hq_bdd ψ₂ ξStar) hY0_int hYm_int hH_int
  have hΦ₁_xi : HasFDerivAt (fun ξ ↦ Φ₁ (stackVec4 ψStar ψ₂Star ξ θStar))
      (0 : EuclideanSpace ℝ (Fin dΞ) →L[ℝ] EuclideanSpace ℝ (Fin p)) ξStar := by
    simp_rw [hsnd]; exact hasFDerivAt_integral_estFnGStarModel_xi_zero sys (pModFamily θStar)
      (eModFamily ψ₂Star) (qFamily ψ₂Star) ξStar hcons hnuc hmod hpMod (hp_meas θStar)
      (hp_bdd θStar) (he_meas ψ₂Star) (he_int ψ₂Star) hγ_meas (hq_meas ψ₂Star) (hq_bdd ψ₂Star)
      hY0_int hYm_int hH_int
  have hΦ₁_theta : HasFDerivAt (fun θ ↦ Φ₁ (stackVec4 ψStar ψ₂Star ξStar θ))
      (0 : EuclideanSpace ℝ (Fin qDim) →L[ℝ] EuclideanSpace ℝ (Fin p)) θStar := by
    simp_rw [hsnd]; exact hasFDerivAt_integral_estFnGStarModel_theta_zero sys pModFamily
      (eModFamily ψ₂Star ξStar) (qFamily ψ₂Star ξStar) θStar hcons hnuc hmod heMod hp_meas
      hp_bdd (he_meas ψ₂Star ξStar) (he_int ψ₂Star ξStar) hγ_meas (hq_meas ψ₂Star ξStar)
      (hq_bdd ψ₂Star ξStar) hY0_int hYm_int hH_int
  let G₁ := estFnGStarModel sys γ (pModFamily θStar) (eModFamily ψ₂Star ξStar) qOpt ψStar
  let G₁Star := estFnGStar sys P γ (pModFamily θStar) qOpt ψStar
  have hG₁_ae : G₁ =ᵐ[P] G₁Star :=
    estFnGStarModel_ae_eq_estFnGStar_of_isCorrectOutcomeModel sys heMod
  have hG₁_lp : MemLp G₁ 2 P := (memLp_estFnGStar sys hpMod hγ_meas
    (hq_opt ▸ hq_meas ψ₂Star ξStar) (hq_opt ▸ hq_bdd ψ₂Star ξStar) hH_lp).ae_eq hG₁_ae.symm
  have hG₁0 : ∫ ω, G₁ ω ∂P = 0 := theorem_DR_unbiased sys hcons hnuc hmod (Or.inl hpMod)
    (hp_meas θStar) (hp_bdd θStar) (he_meas ψ₂Star ξStar) (he_int ψ₂Star ξStar) hγ_meas
    (hq_opt ▸ hq_meas ψ₂Star ξStar) (hq_opt ▸ hq_bdd ψ₂Star ξStar) hY0_int hYm_int hH_int
  have hΨ0 : stackVec (Φ₁ (stackVec4 ψStar ψ₂Star ξStar θStar))
      (Φ_nuis (sndCLM (Fin p) _ (stackVec4 ψStar ψ₂Star ξStar θStar))) = 0 := by
    rw [hsnd, hq_opt, hG₁0, show sndCLM (Fin p) (NuisIdx3 p₂ dΞ qDim)
      (stackVec4 ψStar ψ₂Star ξStar θStar) = stackVec ψ₂Star (stackVec ξStar θStar) from rfl,
      hΦ_nuis0, stackVec_eq_zero_iff]; exact ⟨rfl, rfl⟩
  have hsnd_stack : ∀ a (b : EuclideanSpace ℝ (NuisIdx3 p₂ dΞ qDim)),
      sndCLM (Fin p) (NuisIdx3 p₂ dΞ qDim) (stackVec a b) = b := fun _ _ ↦ rfl
  have hres := joint_diag_stackVec_asymptotic_normal hDψ hDnuis hG₁_lp hS_nuis_lp hG₁0 hS_nuis0 hr
    hΨ0 (hasFDerivAt_stackVec4_fromBlocks_diag hΦ₁_diff hΦ₁_psi hΦ₁_psi2 hΦ₁_xi hΦ₁_theta
      hΦ_nuis_deriv) hjoint_meas hjoint_cons hZ_approx (by simpa only [stackVec4_def, hsnd_stack]
        using heq) hCLT hZ hW
  have hcov_eq : estFnCovMatrix P G₁ = estFnCovMatrix P G₁Star := by
    ext i j; simp only [estFnCovMatrix_def]; rw [Measure.map_congr hG₁_ae]
  exact ⟨hres.1, hcov_eq ▸ hres.2⟩

/-- Working covariance remark: replacing the conditional covariance `Γ^m` by any measurable
bounded working weight `qWork` leaves doubly-robust unbiasedness, consistency, and asymptotic
Gaussian normality completely unaffected. -/
theorem workingCov_DR_unbiased_and_asymptotic_normal [StandardBorelSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ : SNMMParamFn p Cov} {pMod : PropensityFn Cov}
    {eMod : OutcomeModelFn Cov} (qWork : WeightFn p Cov) {ψStar : EuclideanSpace ℝ (Fin p)}
    (V : Matrix (Fin p) (Fin p) ℝ) (hV : IsUnit V.det) (hcons : IsConsistent sys)
    (hnuc : IsNoUnmeasuredConfounding sys P) (hmod : IsCorrectSNMMModel sys P γ ψStar)
    (hpMod_or_heMod :
      IsCorrectPropensityModel sys P pMod ∨ IsCorrectOutcomeModel sys P γ eMod ψStar)
    (hpMod_meas : ∀ m ≤ K, Measurable (pMod m))
    (hpMod_bdd : ∀ m ≤ K, ∃ Cp : ℝ, ∀ x, |pMod m x| ≤ Cp)
    (he_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (eMod m k))
    (he_int : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      Integrable (fun ω ↦ eMod m k (sys.histL m ω)) (P.restrict (sys.overlineAZero m)))
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hq_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (qWork m k))
    (hq_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ x, ‖qWork m k x‖ ≤ C)
    (hY0_int : ∀ k ≤ K + 1, Integrable (sys.Y0 k) P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_int : ∀ k ≤ K + 1, Integrable (mimickingHParam sys γ ψStar k) P)
    (hDR_lp : MemLp (estFnGStarModel sys γ pMod eMod qWork ψStar) 2 P) {ι Ω' ΩG : Type*}
    {Ωn : ι → Type*} [∀ i, MeasurableSpace (Ωn i)] {Pn : (i : ι) → Measure (Ωn i)}
    [∀ i, IsProbabilityMeasure (Pn i)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [MeasurableSpace ΩG] {PG : Measure ΩG} [IsProbabilityMeasure PG]
    {l : Filter ι} [l.IsCountablyGenerated] {r : ι → ℝ}
    {Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {Ψ_est : (i : ι) → Ωn i → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {ψ_hat : (i : ι) → Ωn i → EuclideanSpace ℝ (Fin p)} {U : (i : ι) → Ωn i → ℝ}
    {Z : Ω' → EuclideanSpace ℝ (Fin p)}
    {W : ΩG → EuclideanSpace ℝ (Fin p)} (hr : Tendsto r l atTop)
    (hΨ_at : Ψ ψStar = ∫ ω, estFnGStarModel sys γ pMod eMod qWork ψStar ω ∂P)
    (hΨ_sep : ∀ ε > 0, ∃ δ > 0, ∀ ψ : EuclideanSpace ℝ (Fin p), ε ≤ dist ψ ψStar → δ ≤ ‖Ψ ψ‖)
    (hΨ_deriv : HasFDerivAt Ψ (Matrix.toEuclideanCLM (𝕜 := ℝ) V) ψStar)
    (hψ_meas : ∀ i, AEMeasurable (ψ_hat i) (Pn i)) (happrox : IsApproxZEstimator l Pn Ψ_est ψ_hat)
    (hZ_approx : ∀ ε > 0,
      Tendsto (fun i ↦ (Pn i).real {ω | ε ≤ ‖r i • Ψ_est i ω (ψ_hat i ω)‖}) l (𝓝 0))
    (heq : ∀ ε > 0, Tendsto (fun i ↦ (Pn i).real {ω | ε * ((r i)⁻¹ + ‖ψ_hat i ω - ψStar‖) ≤
      ‖(Ψ_est i ω (ψ_hat i ω) - Ψ (ψ_hat i ω)) - (Ψ_est i ω ψStar - Ψ ψStar)‖}) l (𝓝 0))
    (hU_bound : ∀ i ω ψ, ‖Ψ_est i ω ψ - Ψ ψ‖ ≤ U i ω)
    (hU_tend : ∀ c > 0, Tendsto (fun i ↦ (Pn i).real {ω | c ≤ U i ω}) l (𝓝 0))
    (hCLT : TendstoInDistribution (fun i ω ↦ r i • Ψ_est i ω ψStar) l Z Pn P')
    (hZ : HasLaw Z (multivariateGaussian 0
      (estFnCovMatrix P (estFnGStarModel sys γ pMod eMod qWork ψStar))) P')
    (hW : HasLaw W (multivariateGaussian 0
      (sandwichVar V (estFnCovMatrix P (estFnGStarModel sys γ pMod eMod qWork ψStar)))) PG) :
    ∫ ω, estFnGStarModel sys γ pMod eMod qWork ψStar ω ∂P = 0 ∧
    (∀ ε > 0, Tendsto (fun i ↦ (Pn i).real {ω | ε ≤ dist (ψ_hat i ω) ψStar}) l (𝓝 0)) ∧
    TendstoInDistribution (fun i ω ↦ r i • (ψ_hat i ω - ψStar)) l W Pn PG :=
  ⟨theorem_DR_unbiased sys hcons hnuc hmod hpMod_or_heMod hpMod_meas hpMod_bdd he_meas he_int
      hγ_meas hq_meas hq_bdd hY0_int hYm_int hH_int,
    theorem_DR_consistent_and_asymptotic_normal sys V hV hcons hnuc hmod hpMod_or_heMod
      hpMod_meas hpMod_bdd he_meas he_int hγ_meas hq_meas hq_bdd hY0_int hYm_int hH_int
      hDR_lp hr hΨ_at hΨ_sep hΨ_deriv hψ_meas happrox hZ_approx heq hU_bound hU_tend hCLT hZ hW⟩

omit [MeasurableSpace Cov] sys in
/-- Replacing `Γ^m` by the identity working covariance matrix in `∑_{s > m} W^m_{k,s} q_m^s =
Δ_m(k)` uniquely forces `q_m^k = Δ_m(k)`. -/
lemma identityWorkingCov_weight_eq (q Δ : WeightFn p Cov)
    (hid : ∀ m ≤ K, ∀ k ∈ Finset.Icc (m + 1) (K + 1), ∀ hl,
      (∑ s ∈ Finset.Icc (m + 1) (K + 1), (if k = s then (1 : ℝ) else 0) • q m s hl) = Δ m k hl) :
    ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∀ hl, q m k hl = Δ m k hl := by
  intro m hm k hmk hk hl
  have hmem : k ∈ Finset.Icc (m + 1) (K + 1) := Finset.mem_Icc.mpr ⟨hmk, hk⟩
  have heq := hid m hm k hmem hl
  rw [Finset.sum_eq_single k (fun s _ hsk ↦ by simp [Ne.symm hsk]) (fun h ↦ absurd hmem h)] at heq
  simpa using heq

/-- Identity working covariance specialization (`q_m^k = Δ_m(k)`): replacing `Γ^m` by the
identity matrix gives doubly-robust unbiasedness, consistency, and asymptotic normality. -/
theorem identityWorkingCov_DR_asymptotic_normal [StandardBorelSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {γ : SNMMParamFn p Cov} {pMod : PropensityFn Cov}
    {eMod : OutcomeModelFn Cov} (Δ : WeightFn p Cov) {ψStar : EuclideanSpace ℝ (Fin p)}
    (V : Matrix (Fin p) (Fin p) ℝ) (hV : IsUnit V.det) (hcons : IsConsistent sys)
    (hnuc : IsNoUnmeasuredConfounding sys P) (hmod : IsCorrectSNMMModel sys P γ ψStar)
    (hpMod_or_heMod :
      IsCorrectPropensityModel sys P pMod ∨ IsCorrectOutcomeModel sys P γ eMod ψStar)
    (hpMod_meas : ∀ m ≤ K, Measurable (pMod m))
    (hpMod_bdd : ∀ m ≤ K, ∃ Cp : ℝ, ∀ x, |pMod m x| ≤ Cp)
    (he_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (eMod m k))
    (he_int : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 →
      Integrable (fun ω ↦ eMod m k (sys.histL m ω)) (P.restrict (sys.overlineAZero m)))
    (hγ_meas : ∀ m ≤ K, ∀ k, Measurable (γ ψStar m k))
    (hΔ_meas : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → Measurable (Δ m k))
    (hΔ_bdd : ∀ m ≤ K, ∀ k, m < k → k ≤ K + 1 → ∃ C : ℝ, ∀ x, ‖Δ m k x‖ ≤ C)
    (hY0_int : ∀ k ≤ K + 1, Integrable (sys.Y0 k) P)
    (hYm_int : ∀ m k, m < k → k ≤ K + 1 → Integrable (sys.Ym m k) P)
    (hH_int : ∀ k ≤ K + 1, Integrable (mimickingHParam sys γ ψStar k) P)
    (hDR_lp : MemLp (estFnGStarModel sys γ pMod eMod Δ ψStar) 2 P) {ι Ω' ΩG : Type*}
    {Ωn : ι → Type*} [∀ i, MeasurableSpace (Ωn i)] {Pn : (i : ι) → Measure (Ωn i)}
    [∀ i, IsProbabilityMeasure (Pn i)] [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] [MeasurableSpace ΩG] {PG : Measure ΩG} [IsProbabilityMeasure PG]
    {l : Filter ι} [l.IsCountablyGenerated] {r : ι → ℝ}
    {Ψ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {Ψ_est : (i : ι) → Ωn i → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {ψ_hat : (i : ι) → Ωn i → EuclideanSpace ℝ (Fin p)} {U : (i : ι) → Ωn i → ℝ}
    {Z : Ω' → EuclideanSpace ℝ (Fin p)} {W : ΩG → EuclideanSpace ℝ (Fin p)}
    (hr : Tendsto r l atTop) (hΨ_at : Ψ ψStar = ∫ ω, estFnGStarModel sys γ pMod eMod Δ ψStar ω ∂P)
    (hΨ_sep : ∀ ε > 0, ∃ δ > 0, ∀ ψ : EuclideanSpace ℝ (Fin p), ε ≤ dist ψ ψStar → δ ≤ ‖Ψ ψ‖)
    (hΨ_deriv : HasFDerivAt Ψ (Matrix.toEuclideanCLM (𝕜 := ℝ) V) ψStar)
    (hψ_meas : ∀ i, AEMeasurable (ψ_hat i) (Pn i)) (happrox : IsApproxZEstimator l Pn Ψ_est ψ_hat)
    (hZ_approx : ∀ ε > 0,
      Tendsto (fun i ↦ (Pn i).real {ω | ε ≤ ‖r i • Ψ_est i ω (ψ_hat i ω)‖}) l (𝓝 0))
    (heq : ∀ ε > 0, Tendsto (fun i ↦ (Pn i).real {ω | ε * ((r i)⁻¹ + ‖ψ_hat i ω - ψStar‖) ≤
      ‖(Ψ_est i ω (ψ_hat i ω) - Ψ (ψ_hat i ω)) - (Ψ_est i ω ψStar - Ψ ψStar)‖}) l (𝓝 0))
    (hU_bound : ∀ i ω ψ, ‖Ψ_est i ω ψ - Ψ ψ‖ ≤ U i ω)
    (hU_tend : ∀ c > 0, Tendsto (fun i ↦ (Pn i).real {ω | c ≤ U i ω}) l (𝓝 0))
    (hCLT : TendstoInDistribution (fun i ω ↦ r i • Ψ_est i ω ψStar) l Z Pn P')
    (hZ : HasLaw Z (multivariateGaussian 0
      (estFnCovMatrix P (estFnGStarModel sys γ pMod eMod Δ ψStar))) P')
    (hW : HasLaw W (multivariateGaussian 0
      (sandwichVar V (estFnCovMatrix P (estFnGStarModel sys γ pMod eMod Δ ψStar)))) PG) :
    ∫ ω, estFnGStarModel sys γ pMod eMod Δ ψStar ω ∂P = 0 ∧
    (∀ ε > 0, Tendsto (fun i ↦ (Pn i).real {ω | ε ≤ dist (ψ_hat i ω) ψStar}) l (𝓝 0)) ∧
    TendstoInDistribution (fun i ω ↦ r i • (ψ_hat i ω - ψStar)) l W Pn PG :=
  workingCov_DR_unbiased_and_asymptotic_normal sys Δ V hV hcons hnuc hmod hpMod_or_heMod
    hpMod_meas hpMod_bdd he_meas he_int hγ_meas hΔ_meas hΔ_bdd hY0_int hYm_int hH_int hDR_lp
    hr hΨ_at hΨ_sep hΨ_deriv hψ_meas happrox hZ_approx heq hU_bound hU_tend hCLT hZ hW

end ExpectedDerivativesAndPrelest

end PreliminaryNuisance

end Papers.arxiv_2106_12677

end
