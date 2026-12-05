module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonas Kiessling, Emanuel Ström, Raúl
   Tempone, "Wind Field Reconstruction with Adaptive Random Fourier Features", arXiv:2102.02365,
   https://arxiv.org/abs/2102.02365, DOI: https://doi.org/10.1098/rspa.2021.0236. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02365.Defs
public import PaperLib.Statistics.Nonparametric.HigherMoments
public import Mathlib.Analysis.Complex.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Variance Identities, Fourier Orthogonality, and the Empirical Loss System

This module formalizes quality-of-fit variance identities, $L^2([0, 2\pi]^2)$ orthogonality of
Fourier features, and the block Hermitian optimality system for `empiricalLoss` under standard
Lean axioms.

## Main declarations

* Quality of fit & Monte Carlo variances: `unexplainedVariance_nonneg`,
  `unexplainedVariance_le_one`, `coeffDetermination_eq_one_sub_qualityOfFit`,
  `qualityOfFit_zero_eq_sum_variance`, `coeffDetermination_eq_one_sub_var`,
  `variance_mcQualityEstimate`, `variance_mcQualityDiff`, `sampleVariance_mcQualityDiff_eq`.
* Fourier $L^2([0, 2\pi]^2)$ orthogonality: `squareDomain2D`, `integral_squareDomain2D_cexp_sub`,
  `integral_squareDomain2D_fourier_normSq`,
  `normalized_integral_squareDomain2D_fourierFeatureEval`,
  `normalized_integral_squareDomain2D_fourierDiv`.
* Empirical loss system: `featureMatrix`, `velColVec`, `sobolevDiagMatrix`, `divDiagMatrix`,
  `betaColVec`, `betaPairVec`, `ofBetaPairVec`, `empiricalLoss_eq_matrix_quadForm`,
  `empiricalLossSystemMatrix`, `empiricalLossSystemRhs`, `empiricalLossSystem_iff_coupled`,
  `empiricalLossSystemMatrix_isHermitian`, `empiricalLossSystemMatrix_posSemidef`,
  `empiricalLossSystemMatrix_posDef`, `isEmpiricalLossMinimizer_iff_solves_system`,
  `empiricalLossMinimizer_eq_inv_mulVec`, `existsUnique_empiricalLossMinimizer`.

## Source correspondence

* Section `\label{sec: Quality of fit}` (`main.tex`, lines 92–108,
  eqs. `\eqref{eq: unexplained variance}`, `\eqref{eq: clt std}`, `\eqref{eq: diff std}`).
* Section `\label{sec: Fourier series}` (`main.tex`, lines
  133–164, Remark on `\eqref{eq: empirical loss}`).
-/

public section

namespace Papers.arxiv_2102_02365

open MeasureTheory ProbabilityTheory Matrix
open scoped InnerProductSpace BigOperators ComplexOrder

section QualityOfFitVariance

variable {T : Type*} [MeasurableSpace T]

/-- The fraction of unexplained variance `unexplainedVariance` is always nonnegative. -/
lemma unexplainedVariance_nonneg (ρ : Measure (EuclideanSpace ℝ (Fin 2) × T))
    (fD : T → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → T → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ unexplainedVariance ρ fD u := by
  rw [unexplainedVariance_def]
  exact div_nonneg (qualityOfFit_nonneg ρ fD u) (qualityOfFit_nonneg ρ _ u)

/-- If `fD` has quality of fit at most that of `0`, then `unexplainedVariance ρ fD u ≤ 1`. -/
lemma unexplainedVariance_le_one (ρ : Measure (EuclideanSpace ℝ (Fin 2) × T))
    (fD : T → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → T → EuclideanSpace ℝ (Fin 2))
    (hle : qualityOfFit ρ fD u ≤ qualityOfFit ρ (fun _ _ ↦ 0) u) :
    unexplainedVariance ρ fD u ≤ 1 := by
  rw [unexplainedVariance_def]; exact div_le_one_of_le₀ hle (qualityOfFit_nonneg ρ _ u)

/-- Exact formula for `coeffDetermination` in terms of `qualityOfFit`. -/
lemma coeffDetermination_eq_one_sub_qualityOfFit (ρ : Measure (EuclideanSpace ℝ (Fin 2) × T))
    (fD : T → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → T → EuclideanSpace ℝ (Fin 2)) :
    coeffDetermination ρ fD u =
      1 - qualityOfFit ρ fD u / qualityOfFit ρ (fun _ _ ↦ 0) u := by
  rw [coeffDetermination_def, unexplainedVariance_def]

/-- When `u` has zero mean and finite second moment under `ρ`, the baseline expected squared
norm `qualityOfFit ρ (fun _ _ ↦ 0) u` equals the sum of component variances. -/
theorem qualityOfFit_zero_eq_sum_variance
    (ρ : Measure (EuclideanSpace ℝ (Fin 2) × T)) [IsProbabilityMeasure ρ]
    (u : EuclideanSpace ℝ (Fin 2) → T → EuclideanSpace ℝ (Fin 2))
    (hu_lp : MemLp (fun p : EuclideanSpace ℝ (Fin 2) × T ↦ u p.1 p.2) 2 ρ)
    (hu_mean : ∫ p : EuclideanSpace ℝ (Fin 2) × T, u p.1 p.2 ∂ρ = 0) :
    qualityOfFit ρ (fun _ _ ↦ 0) u = ∑ i : Fin 2, Var[fun p ↦ u p.1 p.2 i; ρ] := by
  let proj : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).comp
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap
  have hcoord_lp : ∀ i : Fin 2, MemLp (fun p : EuclideanSpace ℝ (Fin 2) × T ↦ u p.1 p.2 i) 2 ρ :=
    fun i ↦ (proj i).comp_memLp' hu_lp
  have hcoord_mean : ∀ i : Fin 2, ∫ p : EuclideanSpace ℝ (Fin 2) × T, u p.1 p.2 i ∂ρ = 0 :=
    fun i ↦ by
      simpa [proj, hu_mean] using (proj i).integral_comp_comm (hu_lp.integrable one_le_two)
  rw [qualityOfFit_def, show (fun p : EuclideanSpace ℝ (Fin 2) × T ↦
        ‖(0 : EuclideanSpace ℝ (Fin 2)) - u p.1 p.2‖ ^ 2) =
        fun p ↦ ∑ i : Fin 2, (u p.1 p.2 i) ^ 2 by ext p; simp [EuclideanSpace.norm_sq_eq],
    integral_finsetSum _ fun i _ ↦ (hcoord_lp i).integrable_sq]
  exact Finset.sum_congr rfl fun i _ ↦
    (variance_of_integral_eq_zero (hcoord_lp i).aemeasurable (hcoord_mean i)).symm

/-- When `u` has zero mean and finite second moment under `ρ`, the coefficient of determination
equals `1 - qualityOfFit ρ fD u / ∑ i : Fin 2, Var[fun p ↦ u p.1 p.2 i; ρ]`. -/
theorem coeffDetermination_eq_one_sub_var
    (ρ : Measure (EuclideanSpace ℝ (Fin 2) × T)) [IsProbabilityMeasure ρ]
    (fD : T → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (u : EuclideanSpace ℝ (Fin 2) → T → EuclideanSpace ℝ (Fin 2))
    (hu_lp : MemLp (fun p : EuclideanSpace ℝ (Fin 2) × T ↦ u p.1 p.2) 2 ρ)
    (hu_mean : ∫ p : EuclideanSpace ℝ (Fin 2) × T, u p.1 p.2 ∂ρ = 0) :
    coeffDetermination ρ fD u =
      1 - qualityOfFit ρ fD u / ∑ i : Fin 2, Var[fun p ↦ u p.1 p.2 i; ρ] := by
  rw [coeffDetermination_eq_one_sub_qualityOfFit,
    qualityOfFit_zero_eq_sum_variance ρ u hu_lp hu_mean]

/-- Variance scaling for the Monte Carlo quality-of-fit estimator (eq. `\eqref{eq: clt std}`). -/
theorem variance_mcQualityEstimate {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) {K : ℕ} (hK : K ≠ 0) (Q : Fin K → Ω → ℝ) (v : ℝ)
    (hQ_lp : ∀ k, MemLp (Q k) 2 P) (hQ_var : ∀ k, Var[Q k; P] = v)
    (hQ_indep : Pairwise fun i j ↦ Q i ⟂ᵢ[P] Q j) :
    Var[fun ω ↦ ProbabilityTheory.sampleMean (fun k ↦ Q k ω); P] = v / (K : ℝ) := by
  rw [show (fun ω ↦ ProbabilityTheory.sampleMean (fun k ↦ Q k ω)) =
        fun ω ↦ (K : ℝ)⁻¹ * (∑ k : Fin K, Q k) ω by
      ext ω
      simp [ProbabilityTheory.sampleMean_apply, div_eq_inv_mul],
    variance_const_mul, IndepFun.variance_sum (fun k _ ↦ hQ_lp k) fun i _ j _ hij ↦ hQ_indep hij]
  simp only [hQ_var, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hKr : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK
  field_simp

/-- Variance scaling for paired quality-of-fit differences (eq. `\eqref{eq: diff std}`). -/
theorem variance_mcQualityDiff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (P : Measure Ω) {K : ℕ} (hK : K ≠ 0) (Q₁ Q₂ : Fin K → Ω → ℝ) (v : ℝ)
    (hdiff_lp : ∀ k, MemLp (fun ω ↦ Q₁ k ω - Q₂ k ω) 2 P)
    (hdiff_var : ∀ k, Var[fun ω ↦ Q₁ k ω - Q₂ k ω; P] = v)
    (hdiff_indep : Pairwise fun i j ↦
      (fun ω ↦ Q₁ i ω - Q₂ i ω) ⟂ᵢ[P] (fun ω ↦ Q₁ j ω - Q₂ j ω)) :
    Var[fun ω ↦ ProbabilityTheory.sampleMean (fun k ↦ Q₁ k ω) -
        ProbabilityTheory.sampleMean (fun k ↦ Q₂ k ω); P] =
      v / (K : ℝ) := by
  rw [show (fun ω ↦ ProbabilityTheory.sampleMean (fun k ↦ Q₁ k ω) -
        ProbabilityTheory.sampleMean (fun k ↦ Q₂ k ω)) =
      fun ω ↦ ProbabilityTheory.sampleMean (fun k ↦ Q₁ k ω - Q₂ k ω) by
    ext ω
    simp [ProbabilityTheory.sampleMean_apply, Finset.sum_sub_distrib, sub_div]]
  exact variance_mcQualityEstimate P hK (fun k ω ↦ Q₁ k ω - Q₂ k ω) v
    hdiff_lp hdiff_var hdiff_indep

/-- Sample variance formula for paired quality-of-fit differences (eq. `\eqref{eq: diff std}`),
connecting `ProbabilityTheory.sampleVariance` to the difference of sample means. -/
theorem sampleVariance_mcQualityDiff_eq {ι : Type*} [Fintype ι] (q₁ q₂ : ι → ℝ) :
    ProbabilityTheory.sampleVariance (fun k ↦ q₁ k - q₂ k) =
      (∑ k : ι, ((q₁ k - q₂ k) -
        (ProbabilityTheory.sampleMean q₁ - ProbabilityTheory.sampleMean q₂)) ^ 2) /
        (Fintype.card ι : ℝ) := by
  rw [ProbabilityTheory.sampleVariance_def, ProbabilityTheory.sampleCentralMoment_def]
  have hmean : ProbabilityTheory.sampleMean (fun k ↦ q₁ k - q₂ k) =
      ProbabilityTheory.sampleMean q₁ - ProbabilityTheory.sampleMean q₂ := by
    simp [ProbabilityTheory.sampleMean_apply, Finset.sum_sub_distrib, sub_div]
  rw [hmean]

end QualityOfFitVariance

section FourierOrthogonality

/-- The periodic square domain $[0, 2\pi]^2 \subset \mathbb{R}^2$. -/
def squareDomain2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∀ i : Fin 2, x i ∈ Set.Icc 0 (2 * Real.pi)}

/-- Definitional unfolding of `squareDomain2D`. -/
lemma squareDomain2D_def :
    squareDomain2D =
      {x : EuclideanSpace ℝ (Fin 2) | ∀ i : Fin 2, x i ∈ Set.Icc 0 (2 * Real.pi)} := by rfl

/-- Membership characterization for `squareDomain2D`. -/
@[simp, grind =]
lemma mem_squareDomain2D_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ squareDomain2D ↔ ∀ i : Fin 2, x i ∈ Set.Icc 0 (2 * Real.pi) := Iff.rfl

private lemma squareDomain2D_isCompact : IsCompact squareDomain2D := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ (Fin 2 → ℝ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toHomeomorph
  have he_pre : squareDomain2D =
      e ⁻¹' Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc 0 (2 * Real.pi)) := by
    ext x; simp only [Set.mem_preimage, Set.mem_univ_pi, mem_squareDomain2D_iff]; exact Iff.rfl
  rw [he_pre, e.isCompact_preimage]
  exact isCompact_univ_pi fun _ ↦ isCompact_Icc

private lemma integral_Ioc_cexp_int_mul (k : ℤ) :
    ∫ t in Set.Ioc 0 (2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * (t : ℂ)) =
      if k = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  split_ifs with hk
  · simp [hk]
  · have hc : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    rw [show (fun t : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (t : ℂ))) =
        fun t : ℝ ↦ Complex.exp ((Complex.I * (k : ℂ)) * (t : ℂ)) by ext t; ring_nf,
      integral_exp_mul_complex hc]
    push_cast
    rw [show (Complex.I * (k : ℂ)) * (2 * (Real.pi : ℂ)) =
        (k : ℂ) * (2 * Real.pi * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I]
    simp

/-- Orthogonality of complex exponentials with integer frequencies over `squareDomain2D`. -/
theorem integral_squareDomain2D_cexp_sub (ω ω' : Fin 2 → ℤ) :
    ∫ x in squareDomain2D,
        Complex.exp (Complex.I * ∑ i : Fin 2, ((ω i - ω' i : ℤ) : ℂ) * (x i : ℂ)) =
      if ω = ω' then (2 * Real.pi : ℂ) ^ 2 else 0 := by
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  let sIcc : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) (2 * Real.pi)
  let sIoc : Set (Fin 2 → ℝ) := Set.univ.pi fun _ : Fin 2 ↦ Set.Ioc (0 : ℝ) (2 * Real.pi)
  let g : (Fin 2 → ℝ) → ℂ := fun y ↦
    Complex.exp (Complex.I * ∑ i : Fin 2, ((ω i - ω' i : ℤ) : ℂ) * (y i : ℂ))
  have hpre : e ⁻¹' sIcc = squareDomain2D := by
    ext x; simp only [sIcc, Set.mem_preimage, Set.mem_univ_pi, mem_squareDomain2D_iff]
    exact Iff.rfl
  have hrew : (∫ x in squareDomain2D, g (e x)) = ∫ y in sIcc, g y := by
    rw [← hpre]; exact (PiLp.volume_preserving_ofLp (Fin 2)).setIntegral_preimage_emb
      e.measurableEmbedding g sIcc
  have hs_ae : sIoc =ᵐ[volume] sIcc := by
    rw [volume_pi]; exact Measure.ae_eq_set_pi fun _ _ ↦ Ioc_ae_eq_Icc
  have hmeas : (volume : Measure (Fin 2 → ℝ)).restrict sIoc =
      Measure.pi (fun _ : Fin 2 ↦ (volume : Measure ℝ).restrict (Set.Ioc 0 (2 * Real.pi))) := by
    rw [volume_pi, Measure.restrict_pi_pi]
  have hprod : g = fun y : Fin 2 → ℝ ↦
      ∏ i : Fin 2, Complex.exp (Complex.I * ((ω i - ω' i : ℤ) : ℂ) * (y i : ℂ)) := by
    ext y; simp only [g, Finset.mul_sum, Complex.exp_sum]
    exact Finset.prod_congr rfl fun i _ ↦ by ring_nf
  change (∫ x in squareDomain2D, g (e x)) = _
  rw [hrew, ← setIntegral_congr_set hs_ae, hmeas, hprod,
    MeasureTheory.integral_fintype_prod_eq_prod
      (fun (i : Fin 2) (t : ℝ) ↦ Complex.exp (Complex.I * ((ω i - ω' i : ℤ) : ℂ) * (t : ℂ)))]
  simp_rw [integral_Ioc_cexp_int_mul, sub_eq_zero]
  by_cases h : ω = ω'
  · subst h; simp [sq]
  · rw [ite_eq_right_iff.mpr fun hc ↦ False.elim (h hc)]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i)
      (ite_eq_right_iff.mpr fun hc ↦ False.elim (hi hc))

private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]

/-- General $L^2([0, 2\pi]^2)$ Parseval identity for trigonometric polynomials with distinct
integer lattice frequencies. -/
theorem integral_squareDomain2D_fourier_normSq {K : ℕ}
    (ω : Fin K → (Fin 2 → ℤ)) (hω : Function.Injective ω) (c : Fin K → ℂ) :
    ∫ x in squareDomain2D,
        ‖∑ k : Fin K, c k *
          Complex.exp (Complex.I * ∑ i : Fin 2, ((ω k i : ℤ) : ℂ) * (x i : ℂ))‖ ^ 2 =
      (2 * Real.pi) ^ 2 * ∑ k : Fin K, ‖c k‖ ^ 2 := by
  have hinner_prod : ∀ x : EuclideanSpace ℝ (Fin 2),
      ((‖∑ k : Fin K, c k *
          Complex.exp (Complex.I * ∑ i : Fin 2, ((ω k i : ℤ) : ℂ) * (x i : ℂ))‖ ^ 2 : ℝ) : ℂ) =
      ∑ k : Fin K, ∑ k' : Fin K, (star (c k) * c k') *
        Complex.exp (Complex.I * ∑ i : Fin 2, ((ω k' i - ω k i : ℤ) : ℂ) * (x i : ℂ)) := by
    intro x; rw [← star_mul_self_eq_norm_sq, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k' _ ↦ ?_
    rw [star_mul, show star (Complex.exp (Complex.I * ∑ i : Fin 2, ((ω k i : ℤ) : ℂ) *
          (x i : ℂ))) = Complex.exp (-(Complex.I * ∑ i : Fin 2, ((ω k i : ℤ) : ℂ) *
            (x i : ℂ))) by rw [RCLike.star_def, ← Complex.exp_conj]; congr 1; simp [map_mul],
      mul_comm _ (star (c k)), mul_mul_mul_comm (star (c k)), ← Complex.exp_add,
      show -(Complex.I * ∑ i : Fin 2, ((ω k i : ℤ) : ℂ) * (x i : ℂ)) +
          Complex.I * ∑ i : Fin 2, ((ω k' i : ℤ) : ℂ) * (x i : ℂ) =
          Complex.I * ∑ i : Fin 2, ((ω k' i - ω k i : ℤ) : ℂ) * (x i : ℂ) by
        rw [← mul_neg, ← mul_add, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by push_cast; ring]
  have hint_term : ∀ k k' : Fin K,
      IntegrableOn (fun x : EuclideanSpace ℝ (Fin 2) ↦ (star (c k) * c k') *
          Complex.exp (Complex.I * ∑ i : Fin 2, ((ω k' i - ω k i : ℤ) : ℂ) * (x i : ℂ)))
        squareDomain2D volume := fun k k' ↦
    Continuous.continuousOn (by fun_prop) |>.integrableOn_compact squareDomain2D_isCompact
  refine Complex.ofReal_injective ?_
  rw [← Complex.ofRealLI_apply, ← Complex.ofRealLI.integral_comp_comm]
  simp_rw [Complex.ofRealLI_apply, hinner_prod]
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun k' _ ↦ hint_term k k',
    show (∑ k : Fin K, ∫ x in squareDomain2D, ∑ k' : Fin K, (star (c k) * c k') *
          Complex.exp (Complex.I * ∑ i : Fin 2, ((ω k' i - ω k i : ℤ) : ℂ) * (x i : ℂ))) =
        ∑ k : Fin K, ∑ k' : Fin K, (star (c k) * c k') * ∫ x in squareDomain2D,
          Complex.exp (Complex.I * ∑ i : Fin 2, ((ω k' i - ω k i : ℤ) : ℂ) * (x i : ℂ)) by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [integral_finsetSum _ fun k' _ ↦ hint_term k k']
      exact Finset.sum_congr rfl fun k' _ ↦ integral_const_mul _ _]
  simp_rw [integral_squareDomain2D_cexp_sub]
  have hdiag : (∑ k : Fin K, ∑ k' : Fin K,
        (star (c k) * c k') * if ω k' = ω k then (2 * Real.pi : ℂ) ^ 2 else 0) =
      ∑ k : Fin K, (star (c k) * c k) * (2 * Real.pi : ℂ) ^ 2 := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k (fun k' _ hk' ↦ ?_) (fun h ↦ (h (Finset.mem_univ k)).elim)]
    · simp
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hk' (hω h)), mul_zero]
  rw [hdiag, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [star_mul_self_eq_norm_sq, mul_comm]; push_cast; ring

private lemma inner_intFreq (ω : Fin 2 → ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    (⟪WithLp.toLp 2 (fun i ↦ (ω i : ℝ)), x⟫_ℝ : ℂ) =
      ∑ i : Fin 2, ((ω i : ℤ) : ℂ) * (x i : ℂ) := by
  rw [PiLp.inner_apply]; push_cast; exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]

/-- Normalized $L^2([0, 2\pi]^2)$ orthogonality identity matching `fourierSobolevNormSq` at
`γ = 0`. -/
theorem normalized_integral_squareDomain2D_fourierFeatureEval {K : ℕ}
    (ω : Fin K → (Fin 2 → ℤ)) (hω : Function.Injective ω)
    (β : Fin K → EuclideanSpace ℂ (Fin 2)) :
    ((2 * Real.pi) ^ 2)⁻¹ *
        ∫ x in squareDomain2D,
          ‖fourierFeatureEval (fun k ↦ WithLp.toLp 2 (fun i ↦ (ω k i : ℝ))) β x‖ ^ 2 =
      fourierSobolevNormSq 0 (fun k ↦ WithLp.toLp 2 (fun i ↦ (ω k i : ℝ))) β := by
  have hnorm : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      ‖fourierFeatureEval (fun k ↦ WithLp.toLp 2 (fun i ↦ (ω k i : ℝ))) β x‖ ^ 2) =
      fun x ↦ ∑ i : Fin 2, ‖∑ k : Fin K, β k i *
        Complex.exp (Complex.I * ∑ j : Fin 2, ((ω k j : ℤ) : ℂ) * (x j : ℂ))‖ ^ 2 := by
    ext x; rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [fourierFeatureEval_apply]; simp_rw [inner_intFreq, mul_comm (Complex.exp _) _]
  rw [hnorm, integral_finsetSum _ fun i _ ↦
    Continuous.continuousOn (by fun_prop) |>.integrableOn_compact squareDomain2D_isCompact]
  simp_rw [integral_squareDomain2D_fourier_normSq ω hω _]
  rw [← Finset.mul_sum, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul,
    Finset.sum_comm, fourierSobolevNormSq_def]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [EuclideanSpace.norm_sq_eq]

/-- Normalized $L^2([0, 2\pi]^2)$ orthogonality identity matching `fourierDivNormSq`. -/
theorem normalized_integral_squareDomain2D_fourierDiv {K : ℕ}
    (ω : Fin K → (Fin 2 → ℤ)) (hω : Function.Injective ω)
    (β : Fin K → EuclideanSpace ℂ (Fin 2)) :
    ((2 * Real.pi) ^ 2)⁻¹ *
        ∫ x in squareDomain2D,
          ‖∑ k : Fin K, (Complex.I * ∑ i : Fin 2, ((ω k i : ℤ) : ℂ) * β k i) *
            Complex.exp (Complex.I *
              (⟪WithLp.toLp 2 (fun i ↦ (ω k i : ℝ)), x⟫_ℝ : ℂ))‖ ^ 2 =
      fourierDivNormSq (fun k ↦ WithLp.toLp 2 (fun i ↦ (ω k i : ℝ))) β := by
  simp_rw [inner_intFreq]
  let c : Fin K → ℂ := fun k ↦ Complex.I * ∑ i : Fin 2, ((ω k i : ℤ) : ℂ) * β k i
  change ((2 * Real.pi) ^ 2)⁻¹ * ∫ x in squareDomain2D,
      ‖∑ k : Fin K, c k *
        Complex.exp (Complex.I * ∑ i : Fin 2, ((ω k i : ℤ) : ℂ) * (x i : ℂ))‖ ^ 2 = _
  rw [integral_squareDomain2D_fourier_normSq ω hω c, ← mul_assoc,
    inv_mul_cancel₀ (by positivity), one_mul, fourierDivNormSq_def]
  exact Finset.sum_congr rfl fun k _ ↦ by simp [c, Complex.norm_I]

end FourierOrthogonality

section EmpiricalLossLinearSystem

/-- Fourier design matrix $S_{n,k} = e^{i \omega_k \cdot x_n} \in \mathbb{C}^{N \times K}$. -/
noncomputable def featureMatrix {N K : ℕ}
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (x : Fin N → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin N) (Fin K) ℂ :=
  Matrix.of fun n k ↦ Complex.exp (Complex.I * (⟪ω k, x n⟫_ℝ : ℂ))

/-- Definitional unfolding of `featureMatrix`. -/
lemma featureMatrix_def {N K : ℕ}
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (x : Fin N → EuclideanSpace ℝ (Fin 2)) :
    featureMatrix ω x =
      Matrix.of fun n k ↦ Complex.exp (Complex.I * (⟪ω k, x n⟫_ℝ : ℂ)) := by rfl

/-- Entrywise formula for `featureMatrix`. -/
@[simp, grind =]
lemma featureMatrix_apply {N K : ℕ}
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (n : Fin N) (k : Fin K) :
    featureMatrix ω x n k = Complex.exp (Complex.I * (⟪ω k, x n⟫_ℝ : ℂ)) := by rfl

/-- Velocity measurement column vector $U_i \in \mathbb{C}^N$ for coordinate $i \in \{0, 1\}$. -/
noncomputable def velColVec {N : ℕ}
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : Fin N → ℂ := fun n ↦ (u n i : ℂ)

/-- Definitional unfolding of `velColVec`. -/
lemma velColVec_def {N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    velColVec u i = fun n ↦ (u n i : ℂ) := by rfl

/-- Coordinatewise evaluation of `velColVec`. -/
@[simp, grind =]
lemma velColVec_apply {N : ℕ} (u : Fin N → EuclideanSpace ℝ (Fin 2)) (i : Fin 2) (n : Fin N) :
    velColVec u i n = (u n i : ℂ) := by rfl

/-- Diagonal Sobolev regularization matrix $\Lambda_{k,k} = \lambda(\gamma^2 \|\omega_k\|^4 +
\gamma \|\omega_k\|^2 + 1)$. -/
noncomputable def sobolevDiagMatrix {K : ℕ} (lam γ : ℝ)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.diagonal fun k ↦ ((lam * (γ ^ 2 * ‖ω k‖ ^ 4 + γ * ‖ω k‖ ^ 2 + 1) : ℝ) : ℂ)

/-- Definitional unfolding of `sobolevDiagMatrix`. -/
lemma sobolevDiagMatrix_def {K : ℕ} (lam γ : ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin 2)) :
    sobolevDiagMatrix lam γ ω =
      Matrix.diagonal fun k ↦ ((lam * (γ ^ 2 * ‖ω k‖ ^ 4 + γ * ‖ω k‖ ^ 2 + 1) : ℝ) : ℂ) := by
  rfl

/-- Entrywise formula for `sobolevDiagMatrix`. -/
@[simp, grind =]
lemma sobolevDiagMatrix_apply {K : ℕ} (lam γ : ℝ)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (k l : Fin K) :
    sobolevDiagMatrix lam γ ω k l =
      if k = l then ((lam * (γ ^ 2 * ‖ω k‖ ^ 4 + γ * ‖ω k‖ ^ 2 + 1) : ℝ) : ℂ) else 0 := by
  rw [sobolevDiagMatrix_def, Matrix.diagonal_apply]

/-- `sobolevDiagMatrix` is Hermitian for all real parameters. -/
lemma sobolevDiagMatrix_isHermitian {K : ℕ} (lam γ : ℝ)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) : (sobolevDiagMatrix lam γ ω).IsHermitian := by
  rw [sobolevDiagMatrix_def]
  exact Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun k ↦ Complex.conj_ofReal _)

/-- `sobolevDiagMatrix` is positive semidefinite when `0 ≤ lam` and `0 ≤ γ`. -/
lemma sobolevDiagMatrix_posSemidef {K : ℕ} {lam γ : ℝ} (hlam : 0 ≤ lam) (hγ : 0 ≤ γ)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) : (sobolevDiagMatrix lam γ ω).PosSemidef := by
  rw [sobolevDiagMatrix_def, Matrix.posSemidef_diagonal_iff]
  exact fun k ↦ Complex.zero_le_real.mpr (mul_nonneg hlam (by positivity))

/-- `sobolevDiagMatrix` is positive definite when `0 < lam` and `0 ≤ γ`. -/
lemma sobolevDiagMatrix_posDef {K : ℕ} {lam γ : ℝ} (hlam : 0 < lam) (hγ : 0 ≤ γ)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) : (sobolevDiagMatrix lam γ ω).PosDef := by
  rw [sobolevDiagMatrix_def, Matrix.posDef_diagonal_iff]
  exact fun k ↦ Complex.zero_lt_real.mpr (mul_pos hlam (by positivity))

/-- Diagonal divergence penalty matrix $(D_i)_{k,k} = \sqrt{\eta}\, \omega_{k,i}$. -/
noncomputable def divDiagMatrix {K : ℕ} (eta : ℝ)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (i : Fin 2) : Matrix (Fin K) (Fin K) ℂ :=
  Matrix.diagonal fun k ↦ (Real.sqrt eta : ℂ) * (ω k i : ℂ)

/-- Definitional unfolding of `divDiagMatrix`. -/
lemma divDiagMatrix_def {K : ℕ} (eta : ℝ) (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    divDiagMatrix eta ω i = Matrix.diagonal fun k ↦ (Real.sqrt eta : ℂ) * (ω k i : ℂ) := by rfl

/-- Entrywise formula for `divDiagMatrix`. -/
@[simp, grind =]
lemma divDiagMatrix_apply {K : ℕ} (eta : ℝ)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (i : Fin 2) (k l : Fin K) :
    divDiagMatrix eta ω i k l = if k = l then (Real.sqrt eta : ℂ) * (ω k i : ℂ) else 0 := by
  rw [divDiagMatrix_def, Matrix.diagonal_apply]

/-- `divDiagMatrix` is self-adjoint (Hermitian). -/
@[simp]
lemma divDiagMatrix_conjTranspose {K : ℕ} (eta : ℝ)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (divDiagMatrix eta ω i)ᴴ = divDiagMatrix eta ω i := by
  rw [divDiagMatrix_def]
  exact Matrix.isHermitian_diagonal_of_self_adjoint _
    (funext fun k ↦ by simp [star_mul, Complex.conj_ofReal, mul_comm])

/-- Column vector $\beta_i \in \mathbb{C}^K$ of Fourier amplitudes for coordinate $i$. -/
noncomputable def betaColVec {K : ℕ}
    (β : Fin K → EuclideanSpace ℂ (Fin 2)) (i : Fin 2) : Fin K → ℂ := fun k ↦ β k i

/-- Definitional unfolding of `betaColVec`. -/
lemma betaColVec_def {K : ℕ} (β : Fin K → EuclideanSpace ℂ (Fin 2)) (i : Fin 2) :
    betaColVec β i = fun k ↦ β k i := by rfl

/-- Coordinatewise evaluation of `betaColVec`. -/
@[simp, grind =]
lemma betaColVec_apply {K : ℕ} (β : Fin K → EuclideanSpace ℂ (Fin 2)) (i : Fin 2) (k : Fin K) :
    betaColVec β i k = β k i := by rfl

/-- Stacked vector $(\beta_0, \beta_1)$ in `Fin 2 × Fin K → ℂ`. -/
noncomputable def betaPairVec {K : ℕ}
    (β : Fin K → EuclideanSpace ℂ (Fin 2)) : Fin 2 × Fin K → ℂ := fun p ↦ β p.2 p.1

/-- Definitional unfolding of `betaPairVec`. -/
lemma betaPairVec_def {K : ℕ} (β : Fin K → EuclideanSpace ℂ (Fin 2)) :
    betaPairVec β = fun p : Fin 2 × Fin K ↦ β p.2 p.1 := by rfl

/-- Coordinatewise evaluation of `betaPairVec`. -/
@[simp, grind =]
lemma betaPairVec_apply {K : ℕ}
    (β : Fin K → EuclideanSpace ℂ (Fin 2)) (i : Fin 2) (k : Fin K) :
    betaPairVec β (i, k) = β k i := by rfl

/-- Unstack a vector in `Fin 2 × Fin K → ℂ` back into `Fin K → EuclideanSpace ℂ (Fin 2)`. -/
noncomputable def ofBetaPairVec {K : ℕ} (z : Fin 2 × Fin K → ℂ) :
    Fin K → EuclideanSpace ℂ (Fin 2) := fun k ↦ WithLp.toLp 2 (fun i ↦ z (i, k))

/-- Definitional unfolding of `ofBetaPairVec`. -/
lemma ofBetaPairVec_def {K : ℕ} (z : Fin 2 × Fin K → ℂ) :
    ofBetaPairVec z = fun k ↦ WithLp.toLp 2 (fun i ↦ z (i, k)) := by rfl

/-- Coordinatewise evaluation of `ofBetaPairVec`. -/
@[simp, grind =]
lemma ofBetaPairVec_apply {K : ℕ} (z : Fin 2 × Fin K → ℂ) (k : Fin K) (i : Fin 2) :
    ofBetaPairVec z k i = z (i, k) := by rfl

/-- Left-inverse roundtrip from `betaPairVec` to `ofBetaPairVec`. -/
@[simp]
lemma ofBetaPairVec_betaPairVec {K : ℕ} (β : Fin K → EuclideanSpace ℂ (Fin 2)) :
    ofBetaPairVec (betaPairVec β) = β := by ext k i; simp

/-- Right-inverse roundtrip from `ofBetaPairVec` to `betaPairVec`. -/
@[simp]
lemma betaPairVec_ofBetaPairVec {K : ℕ} (z : Fin 2 × Fin K → ℂ) :
    betaPairVec (ofBetaPairVec z) = z := by ext ⟨i, k⟩; simp

/-- Matrix-quadratic-form identity for `empiricalLoss` (Section 3.1.1 Remark, eq. line 156)
for `0 ≤ eta`. -/
theorem empiricalLoss_eq_matrix_quadForm {N K : ℕ} {lam eta γ : ℝ} (heta : 0 ≤ eta)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (x u : Fin N → EuclideanSpace ℝ (Fin 2))
    (β : Fin K → EuclideanSpace ℂ (Fin 2)) :
    (empiricalLoss lam eta γ ω x u β : ℂ) =
      star (divDiagMatrix eta ω 0 *ᵥ betaColVec β 0 +
          divDiagMatrix eta ω 1 *ᵥ betaColVec β 1) ⬝ᵥ
        (divDiagMatrix eta ω 0 *ᵥ betaColVec β 0 +
          divDiagMatrix eta ω 1 *ᵥ betaColVec β 1) +
      ∑ i : Fin 2,
        ((N : ℂ)⁻¹ *
          (star (featureMatrix ω x *ᵥ betaColVec β i - velColVec u i) ⬝ᵥ
            (featureMatrix ω x *ᵥ betaColVec β i - velColVec u i)) +
          star (betaColVec β i) ⬝ᵥ (sobolevDiagMatrix lam γ ω *ᵥ betaColVec β i)) := by
  have hdiv : star (divDiagMatrix eta ω 0 *ᵥ betaColVec β 0 +
        divDiagMatrix eta ω 1 *ᵥ betaColVec β 1) ⬝ᵥ
      (divDiagMatrix eta ω 0 *ᵥ betaColVec β 0 +
        divDiagMatrix eta ω 1 *ᵥ betaColVec β 1) = ((eta * fourierDivNormSq ω β : ℝ) : ℂ) := by
    rw [fourierDivNormSq_def, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    simp only [dotProduct, Pi.star_apply, Pi.add_apply, divDiagMatrix_def,
      Matrix.mulVec_diagonal, betaColVec_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsum : (Real.sqrt eta : ℂ) * (ω k 0 : ℂ) * β k 0 +
        (Real.sqrt eta : ℂ) * (ω k 1 : ℂ) * β k 1 =
        (Real.sqrt eta : ℂ) * ∑ i : Fin 2, (ω k i : ℂ) * β k i := by rw [Fin.sum_univ_two]; ring
    rw [hsum, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, mul_assoc,
      ← mul_assoc (Real.sqrt eta : ℂ),
      show (Real.sqrt eta : ℂ) * (Real.sqrt eta : ℂ) = (eta : ℂ) by
        exact_mod_cast Real.mul_self_sqrt heta,
      mul_left_comm (star (∑ i : Fin 2, (ω k i : ℂ) * β k i)),
      star_mul_self_eq_norm_sq, Complex.ofReal_pow]
  have hdata : ∑ i : Fin 2, (N : ℂ)⁻¹ *
      (star (featureMatrix ω x *ᵥ betaColVec β i - velColVec u i) ⬝ᵥ
        (featureMatrix ω x *ᵥ betaColVec β i - velColVec u i)) =
      (((N : ℝ)⁻¹ * ∑ n : Fin N,
        ‖fourierFeatureEval ω β (x n) - realToComplexVec (u n)‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_sum,
      ← Finset.mul_sum]; congr 1
    simp only [dotProduct, Pi.star_apply, Pi.sub_apply, Matrix.mulVec, featureMatrix_apply,
      betaColVec_apply, velColVec_apply]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.sub_apply, fourierFeatureEval_apply, realToComplexVec_apply,
      ← star_mul_self_eq_norm_sq]
  have hsob : ∑ i : Fin 2,
      star (betaColVec β i) ⬝ᵥ (sobolevDiagMatrix lam γ ω *ᵥ betaColVec β i) =
      ((lam * fourierSobolevNormSq γ ω β : ℝ) : ℂ) := by
    rw [fourierSobolevNormSq_def, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    simp only [dotProduct, Pi.star_apply, sobolevDiagMatrix_def, Matrix.mulVec_diagonal,
      betaColVec_apply]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq (β k), Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← star_mul_self_eq_norm_sq]; ring
  rw [empiricalLoss_def, Complex.ofReal_add, Complex.ofReal_add, hdiv, Finset.sum_add_distrib,
    hdata, hsob]; ring

/-- Block Hermitian system matrix $A \in \mathbb{C}^{(2K) \times (2K)}$ associated with
`empiricalLoss`. -/
noncomputable def empiricalLossSystemMatrix {N K : ℕ} (lam eta γ : ℝ)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (x : Fin N → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℂ :=
  Matrix.of fun (i, k) (j, l) ↦
    (if i = j then
      (N : ℂ)⁻¹ * ((featureMatrix ω x)ᴴ * featureMatrix ω x) k l + sobolevDiagMatrix lam γ ω k l
    else 0) + ((divDiagMatrix eta ω i)ᴴ * divDiagMatrix eta ω j) k l

/-- Definitional unfolding of `empiricalLossSystemMatrix`. -/
lemma empiricalLossSystemMatrix_def {N K : ℕ} (lam eta γ : ℝ)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (x : Fin N → EuclideanSpace ℝ (Fin 2)) :
    empiricalLossSystemMatrix lam eta γ ω x = Matrix.of fun (i, k) (j, l) ↦
      (if i = j then
        (N : ℂ)⁻¹ * ((featureMatrix ω x)ᴴ * featureMatrix ω x) k l + sobolevDiagMatrix lam γ ω k l
      else 0) + ((divDiagMatrix eta ω i)ᴴ * divDiagMatrix eta ω j) k l := by rfl

/-- Blockwise entry formula for `empiricalLossSystemMatrix`. -/
@[simp, grind =]
lemma empiricalLossSystemMatrix_apply {N K : ℕ} (lam eta γ : ℝ)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (x : Fin N → EuclideanSpace ℝ (Fin 2))
    (i j : Fin 2) (k l : Fin K) :
    empiricalLossSystemMatrix lam eta γ ω x (i, k) (j, l) =
      (if i = j then
        (N : ℂ)⁻¹ * ((featureMatrix ω x)ᴴ * featureMatrix ω x) k l + sobolevDiagMatrix lam γ ω k l
      else 0) + ((divDiagMatrix eta ω i)ᴴ * divDiagMatrix eta ω j) k l := by rfl

/-- Right-hand side vector $b = (\frac{1}{N} S^\dag U_0, \frac{1}{N} S^\dag U_1)$ of the
optimality system for `empiricalLoss`. -/
noncomputable def empiricalLossSystemRhs {N K : ℕ}
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (x u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    Fin 2 × Fin K → ℂ :=
  fun (i, k) ↦ (N : ℂ)⁻¹ * ((featureMatrix ω x)ᴴ *ᵥ velColVec u i) k

/-- Definitional unfolding of `empiricalLossSystemRhs`. -/
lemma empiricalLossSystemRhs_def {N K : ℕ}
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (x u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    empiricalLossSystemRhs ω x u =
      fun (i, k) ↦ (N : ℂ)⁻¹ * ((featureMatrix ω x)ᴴ *ᵥ velColVec u i) k := by rfl

/-- Blockwise evaluation of `empiricalLossSystemRhs`. -/
@[simp, grind =]
lemma empiricalLossSystemRhs_apply {N K : ℕ}
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (x u : Fin N → EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) (k : Fin K) :
    empiricalLossSystemRhs ω x u (i, k) =
      (N : ℂ)⁻¹ * ((featureMatrix ω x)ᴴ *ᵥ velColVec u i) k := by rfl

/-- Equivalence between the stacked linear system `A *ᵥ betaPairVec β = b` and the two
coupled $K \times K$ block equations from Section 3.1.1 Remark (lines 160–161). -/
theorem empiricalLossSystem_iff_coupled {N K : ℕ} (lam eta γ : ℝ)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2))
    (x u : Fin N → EuclideanSpace ℝ (Fin 2))
    (β : Fin K → EuclideanSpace ℂ (Fin 2)) :
    empiricalLossSystemMatrix lam eta γ ω x *ᵥ betaPairVec β =
        empiricalLossSystemRhs ω x u ↔
      (((N : ℂ)⁻¹ • ((featureMatrix ω x)ᴴ * featureMatrix ω x) +
          sobolevDiagMatrix lam γ ω +
          (divDiagMatrix eta ω 0)ᴴ * divDiagMatrix eta ω 0) *ᵥ betaColVec β 0 +
          ((divDiagMatrix eta ω 0)ᴴ * divDiagMatrix eta ω 1) *ᵥ betaColVec β 1 =
        (N : ℂ)⁻¹ • ((featureMatrix ω x)ᴴ *ᵥ velColVec u 0)) ∧
      (((N : ℂ)⁻¹ • ((featureMatrix ω x)ᴴ * featureMatrix ω x) +
          sobolevDiagMatrix lam γ ω +
          (divDiagMatrix eta ω 1)ᴴ * divDiagMatrix eta ω 1) *ᵥ betaColVec β 1 +
          ((divDiagMatrix eta ω 1)ᴴ * divDiagMatrix eta ω 0) *ᵥ betaColVec β 0 =
        (N : ℂ)⁻¹ • ((featureMatrix ω x)ᴴ *ᵥ velColVec u 1)) := by
  have hmulVec_row : ∀ i : Fin 2, ∀ k : Fin K,
      (empiricalLossSystemMatrix lam eta γ ω x *ᵥ betaPairVec β) (i, k) =
        (((N : ℂ)⁻¹ • ((featureMatrix ω x)ᴴ * featureMatrix ω x) +
          sobolevDiagMatrix lam γ ω) *ᵥ betaColVec β i) k +
        (((divDiagMatrix eta ω i)ᴴ * divDiagMatrix eta ω 0) *ᵥ betaColVec β 0 +
          ((divDiagMatrix eta ω i)ᴴ * divDiagMatrix eta ω 1) *ᵥ betaColVec β 1) k := by
    intro i k
    simp only [Matrix.mulVec, dotProduct]
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    simp only [empiricalLossSystemMatrix_apply, betaPairVec_apply, Pi.add_apply, Matrix.mulVec,
      dotProduct, betaColVec_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fin_cases i <;> simp [Finset.sum_add_distrib, add_mul] <;> ring
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · ext k; simpa [hmulVec_row 0 k, empiricalLossSystemRhs_apply, Matrix.add_mulVec,
        add_assoc] using congr_fun h (0, k)
    · ext k; simpa [hmulVec_row 1 k, empiricalLossSystemRhs_apply, Matrix.add_mulVec,
        add_assoc, add_comm, add_left_comm] using congr_fun h (1, k)
  · rintro ⟨h0, h1⟩
    ext ⟨i, k⟩; rw [hmulVec_row i k, empiricalLossSystemRhs_apply]
    fin_cases i
    · simpa [Matrix.add_mulVec, add_assoc] using congr_fun h0 k
    · simpa [Matrix.add_mulVec, add_assoc, add_comm, add_left_comm] using congr_fun h1 k

private noncomputable def featureBlockMatrix {N K : ℕ}
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (x : Fin N → EuclideanSpace ℝ (Fin 2)) :
    Matrix (Fin 2 × Fin N) (Fin 2 × Fin K) ℂ :=
  Matrix.of fun (i, n) (j, k) ↦ if i = j then featureMatrix ω x n k else 0

private noncomputable def sobolevBlockMatrix {K : ℕ} (lam γ : ℝ)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2 × Fin K) (Fin 2 × Fin K) ℂ :=
  Matrix.diagonal fun p : Fin 2 × Fin K ↦
    ((lam * (γ ^ 2 * ‖ω p.2‖ ^ 4 + γ * ‖ω p.2‖ ^ 2 + 1) : ℝ) : ℂ)

private noncomputable def divRowBlockMatrix {K : ℕ} (eta : ℝ)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) : Matrix (Fin K) (Fin 2 × Fin K) ℂ :=
  Matrix.of fun r (j, k) ↦ divDiagMatrix eta ω j r k

private noncomputable def velPairVec {N : ℕ}
    (u : Fin N → EuclideanSpace ℝ (Fin 2)) : Fin 2 × Fin N → ℂ := fun (i, n) ↦ velColVec u i n

private lemma empiricalLossSystemMatrix_eq_decomp {N K : ℕ} (lam eta γ : ℝ)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (x : Fin N → EuclideanSpace ℝ (Fin 2)) :
    empiricalLossSystemMatrix lam eta γ ω x =
      (N : ℂ)⁻¹ • ((featureBlockMatrix ω x)ᴴ * featureBlockMatrix ω x) +
        sobolevBlockMatrix lam γ ω + (divRowBlockMatrix eta ω)ᴴ * divRowBlockMatrix eta ω := by
  ext ⟨i, k⟩ ⟨j, l⟩
  simp only [empiricalLossSystemMatrix_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.conjTranspose_apply, featureBlockMatrix, sobolevBlockMatrix,
    divRowBlockMatrix, Matrix.of_apply, Matrix.diagonal_apply, Prod.mk.injEq]
  rw [Fintype.sum_prod_type]
  have hS : (∑ i' : Fin 2, ∑ n : Fin N,
      star (if i' = i then featureMatrix ω x n k else 0) *
        (if i' = j then featureMatrix ω x n l else 0)) =
      if i = j then ((featureMatrix ω x)ᴴ * featureMatrix ω x) k l else 0 := by
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j <;> simp [hij, Matrix.mul_apply, Matrix.conjTranspose_apply]
    · intro i' _ hi'; simp [hi']
    · intro h; exact (h (Finset.mem_univ i)).elim
  rw [hS]; by_cases hij : i = j
  · subst hij; simp [Matrix.mul_apply, Matrix.conjTranspose_apply, sobolevDiagMatrix_apply]
  · simp [hij]

private lemma featureBlock_scaled_posSemidef {N K : ℕ}
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (x : Fin N → EuclideanSpace ℝ (Fin 2)) :
    ((N : ℂ)⁻¹ • ((featureBlockMatrix ω x)ᴴ * featureBlockMatrix ω x)).PosSemidef := by
  have hN : (0 : ℂ) ≤ (N : ℂ)⁻¹ := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact Complex.zero_le_real.mpr (by positivity)
  exact (Matrix.posSemidef_conjTranspose_mul_self (featureBlockMatrix ω x)).smul hN

private lemma divRowBlockMatrix_conjTranspose_mul_self_posSemidef {K : ℕ} {eta : ℝ}
    (heta : 0 ≤ eta) (ω : Fin K → EuclideanSpace ℝ (Fin 2)) :
    ((divRowBlockMatrix eta ω)ᴴ * divRowBlockMatrix eta ω).PosSemidef := by
  have hD : divRowBlockMatrix eta ω = (Real.sqrt eta : ℂ) • divRowBlockMatrix 1 ω := by
    ext r ⟨j, k⟩
    simp [divRowBlockMatrix, mul_ite]
  have hmul : (divRowBlockMatrix eta ω)ᴴ * divRowBlockMatrix eta ω =
      (eta : ℂ) • ((divRowBlockMatrix 1 ω)ᴴ * divRowBlockMatrix 1 ω) := by
    rw [hD, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      show (Real.sqrt eta : ℂ) * (Real.sqrt eta : ℂ) = (eta : ℂ) by
        exact_mod_cast Real.mul_self_sqrt heta]
  rw [hmul]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).smul (Complex.zero_le_real.mpr heta)

/-- The block matrix `empiricalLossSystemMatrix` is Hermitian for all real parameters. -/
theorem empiricalLossSystemMatrix_isHermitian {N K : ℕ} (lam eta γ : ℝ)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (x : Fin N → EuclideanSpace ℝ (Fin 2)) :
    (empiricalLossSystemMatrix lam eta γ ω x).IsHermitian := by
  rw [empiricalLossSystemMatrix_eq_decomp]
  have h1 : ((N : ℂ)⁻¹ • ((featureBlockMatrix ω x)ᴴ * featureBlockMatrix ω x)).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_inv,
      Complex.conj_natCast, (Matrix.isHermitian_conjTranspose_mul_self _).eq]
  have h2 : (sobolevBlockMatrix lam γ ω).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun p ↦ Complex.conj_ofReal _)
  exact (h1.add h2).add (Matrix.isHermitian_conjTranspose_mul_self _)

/-- The block matrix `empiricalLossSystemMatrix` is positive semidefinite whenever
`0 ≤ lam`, `0 ≤ eta`, and `0 ≤ γ`. -/
theorem empiricalLossSystemMatrix_posSemidef {N K : ℕ} {lam eta γ : ℝ}
    (hlam : 0 ≤ lam) (heta : 0 ≤ eta) (hγ : 0 ≤ γ)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (x : Fin N → EuclideanSpace ℝ (Fin 2)) :
    (empiricalLossSystemMatrix lam eta γ ω x).PosSemidef := by
  rw [empiricalLossSystemMatrix_eq_decomp]
  have h2 : (sobolevBlockMatrix lam γ ω).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr fun p ↦
      Complex.zero_le_real.mpr (mul_nonneg hlam (by positivity))
  exact ((featureBlock_scaled_posSemidef ω x).add h2).add
    (divRowBlockMatrix_conjTranspose_mul_self_posSemidef heta ω)

/-- The block matrix `empiricalLossSystemMatrix` is positive definite (hence invertible for all
sample counts `N`, including `N = 0`) whenever `0 < lam`, `0 ≤ eta`, and `0 ≤ γ`. -/
theorem empiricalLossSystemMatrix_posDef {N K : ℕ} {lam eta γ : ℝ}
    (hlam : 0 < lam) (heta : 0 ≤ eta) (hγ : 0 ≤ γ)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (x : Fin N → EuclideanSpace ℝ (Fin 2)) :
    (empiricalLossSystemMatrix lam eta γ ω x).PosDef := by
  rw [empiricalLossSystemMatrix_eq_decomp]
  have h2 : (sobolevBlockMatrix lam γ ω).PosDef :=
    Matrix.posDef_diagonal_iff.mpr fun p ↦
      Complex.zero_lt_real.mpr (mul_pos hlam (by positivity))
  exact (h2.posSemidef_add (featureBlock_scaled_posSemidef ω x)).add_posSemidef
    (divRowBlockMatrix_conjTranspose_mul_self_posSemidef heta ω)

private lemma empiricalLoss_cast_eq_quad {N K : ℕ} {lam eta γ : ℝ} (heta : 0 ≤ eta)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (x u : Fin N → EuclideanSpace ℝ (Fin 2))
    (β : Fin K → EuclideanSpace ℂ (Fin 2)) :
    (empiricalLoss lam eta γ ω x u β : ℂ) =
      star (betaPairVec β) ⬝ᵥ (empiricalLossSystemMatrix lam eta γ ω x *ᵥ betaPairVec β) -
      star (betaPairVec β) ⬝ᵥ empiricalLossSystemRhs ω x u -
      star (empiricalLossSystemRhs ω x u) ⬝ᵥ betaPairVec β +
      (N : ℂ)⁻¹ * (star (velPairVec u) ⬝ᵥ velPairVec u) := by
  rw [empiricalLoss_eq_matrix_quadForm heta ω x u β, empiricalLossSystemMatrix_eq_decomp]
  set z := betaPairVec β; set S₂ := featureBlockMatrix ω x
  set Λ₂ := sobolevBlockMatrix lam γ ω; set D₂ := divRowBlockMatrix eta ω; set U₂ := velPairVec u
  have hS₂z : S₂ *ᵥ z = fun p : Fin 2 × Fin N ↦ (featureMatrix ω x *ᵥ betaColVec β p.1) p.2 := by
    ext ⟨i, n⟩; simp only [S₂, z, featureBlockMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Fintype.sum_prod_type, betaPairVec_apply, betaColVec_apply]
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm])
      (fun h ↦ (h (Finset.mem_univ i)).elim)]; simp
  have hDterm : star (divDiagMatrix eta ω 0 *ᵥ betaColVec β 0 +
      divDiagMatrix eta ω 1 *ᵥ betaColVec β 1) ⬝ᵥ (divDiagMatrix eta ω 0 *ᵥ betaColVec β 0 +
        divDiagMatrix eta ω 1 *ᵥ betaColVec β 1) = star z ⬝ᵥ ((D₂ᴴ * D₂) *ᵥ z) := by
    have hD₂z : D₂ *ᵥ z =
        divDiagMatrix eta ω 0 *ᵥ betaColVec β 0 + divDiagMatrix eta ω 1 *ᵥ betaColVec β 1 := by
      ext r; simp [D₂, z, divRowBlockMatrix, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
        Fin.sum_univ_two]
    rw [← hD₂z, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
  have hΛterm : (∑ i : Fin 2, star (betaColVec β i) ⬝ᵥ
      (sobolevDiagMatrix lam γ ω *ᵥ betaColVec β i)) = star z ⬝ᵥ (Λ₂ *ᵥ z) := by
    simp only [Λ₂, z, sobolevBlockMatrix, sobolevDiagMatrix_def, dotProduct, Pi.star_apply,
      Matrix.mulVec_diagonal, Fintype.sum_prod_type, betaPairVec_apply, betaColVec_apply]
  have hS₂H_U : (N : ℂ)⁻¹ • (S₂ᴴ *ᵥ U₂) = empiricalLossSystemRhs ω x u := by
    ext ⟨i, k⟩; simp only [S₂, U₂, featureBlockMatrix, velPairVec, Matrix.mulVec, dotProduct,
      Matrix.conjTranspose_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
      Fintype.sum_prod_type, empiricalLossSystemRhs_apply]
    congr 1; rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj])
      (fun h ↦ (h (Finset.mem_univ i)).elim)]; simp
  have hUterm : (∑ i : Fin 2, (N : ℂ)⁻¹ * (star (featureMatrix ω x *ᵥ betaColVec β i -
      velColVec u i) ⬝ᵥ (featureMatrix ω x *ᵥ betaColVec β i - velColVec u i))) =
      (N : ℂ)⁻¹ * (star (S₂ *ᵥ z - U₂) ⬝ᵥ (S₂ *ᵥ z - U₂)) := by
    rw [← Finset.mul_sum]; congr 1
    simp only [dotProduct, Pi.star_apply, Pi.sub_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_; rw [hS₂z]; rfl
  have hSU_expand : star (S₂ *ᵥ z - U₂) ⬝ᵥ (S₂ *ᵥ z - U₂) =
      star z ⬝ᵥ ((S₂ᴴ * S₂) *ᵥ z) - star z ⬝ᵥ (S₂ᴴ *ᵥ U₂) -
        star (S₂ᴴ *ᵥ U₂) ⬝ᵥ z + star U₂ ⬝ᵥ U₂ := by
    simp only [star_sub, sub_dotProduct, dotProduct_sub]
    rw [show star (S₂ *ᵥ z) ⬝ᵥ (S₂ *ᵥ z) = star z ⬝ᵥ ((S₂ᴴ * S₂) *ᵥ z) by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec],
      show star (S₂ *ᵥ z) ⬝ᵥ U₂ = star z ⬝ᵥ (S₂ᴴ *ᵥ U₂) by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec],
      show star U₂ ⬝ᵥ (S₂ *ᵥ z) = star (S₂ᴴ *ᵥ U₂) ⬝ᵥ z by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.conjTranspose_conjTranspose]]
    ring
  rw [Finset.sum_add_distrib, hUterm, hΛterm, hDterm, hSU_expand,
    show star z ⬝ᵥ (((N : ℂ)⁻¹ • (S₂ᴴ * S₂) + Λ₂ + D₂ᴴ * D₂) *ᵥ z) =
        (N : ℂ)⁻¹ * (star z ⬝ᵥ ((S₂ᴴ * S₂) *ᵥ z)) + star z ⬝ᵥ (Λ₂ *ᵥ z) +
          star z ⬝ᵥ ((D₂ᴴ * D₂) *ᵥ z) by
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul], ← hS₂H_U]
  simp only [star_smul, show star ((N : ℂ)⁻¹) = (N : ℂ)⁻¹ by simp, dotProduct_smul,
    smul_dotProduct, smul_eq_mul]; ring

private lemma empiricalLoss_diff_eq {N K : ℕ} {lam eta γ : ℝ} (heta : 0 ≤ eta)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (x u : Fin N → EuclideanSpace ℝ (Fin 2))
    (β : Fin K → EuclideanSpace ℂ (Fin 2)) (h : Fin 2 × Fin K → ℂ) :
    empiricalLoss lam eta γ ω x u (ofBetaPairVec (betaPairVec β + h)) -
        empiricalLoss lam eta γ ω x u β =
      (star h ⬝ᵥ (empiricalLossSystemMatrix lam eta γ ω x *ᵥ h)).re +
      2 * (star h ⬝ᵥ (empiricalLossSystemMatrix lam eta γ ω x *ᵥ betaPairVec β -
          empiricalLossSystemRhs ω x u)).re := by
  set A := empiricalLossSystemMatrix lam eta γ ω x
  set b := empiricalLossSystemRhs ω x u; set z := betaPairVec β
  have hcast : ((empiricalLoss lam eta γ ω x u (ofBetaPairVec (z + h)) -
        empiricalLoss lam eta γ ω x u β : ℝ) : ℂ) =
      star h ⬝ᵥ (A *ᵥ h) + star h ⬝ᵥ (A *ᵥ z - b) + star (A *ᵥ z - b) ⬝ᵥ h := by
    push_cast
    rw [empiricalLoss_cast_eq_quad heta ω x u (ofBetaPairVec (z + h)),
      empiricalLoss_cast_eq_quad heta ω x u β, betaPairVec_ofBetaPairVec,
      show star (z + h) ⬝ᵥ (A *ᵥ (z + h)) = star z ⬝ᵥ (A *ᵥ z) + star z ⬝ᵥ (A *ᵥ h) +
          star h ⬝ᵥ (A *ᵥ z) + star h ⬝ᵥ (A *ᵥ h) by
        simp only [star_add, Matrix.mulVec_add, add_dotProduct, dotProduct_add]; ring,
      show star z ⬝ᵥ (A *ᵥ h) = star (A *ᵥ z) ⬝ᵥ h by
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
          (empiricalLossSystemMatrix_isHermitian lam eta γ ω x).eq],
      show star (z + h) ⬝ᵥ b = star z ⬝ᵥ b + star h ⬝ᵥ b by simp [star_add, add_dotProduct],
      show star b ⬝ᵥ (z + h) = star b ⬝ᵥ z + star b ⬝ᵥ h by simp [dotProduct_add]]
    simp only [star_sub, sub_dotProduct, dotProduct_sub]; ring
  have hre := congr_arg Complex.re hcast
  simp only [Complex.ofReal_re, Complex.add_re] at hre
  have hsymm_re : (star (A *ᵥ z - b) ⬝ᵥ h).re = (star h ⬝ᵥ (A *ᵥ z - b)).re := by
    rw [← Complex.conj_re (star h ⬝ᵥ (A *ᵥ z - b)), ← RCLike.star_def, star_dotProduct]
  linarith

/-- First-order optimality characterization for `empiricalLoss`: when `0 ≤ lam`, `0 ≤ eta`, and
`0 ≤ γ`, `β` minimizes `empiricalLoss` iff `betaPairVec β` solves `A *ᵥ z = b`. -/
theorem isEmpiricalLossMinimizer_iff_solves_system {N K : ℕ} {lam eta γ : ℝ}
    (hlam : 0 ≤ lam) (heta : 0 ≤ eta) (hγ : 0 ≤ γ)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (x u : Fin N → EuclideanSpace ℝ (Fin 2))
    (β : Fin K → EuclideanSpace ℂ (Fin 2)) :
    IsEmpiricalLossMinimizer lam eta γ ω x u β ↔
      empiricalLossSystemMatrix lam eta γ ω x *ᵥ betaPairVec β =
        empiricalLossSystemRhs ω x u := by
  set A := empiricalLossSystemMatrix lam eta γ ω x; set b := empiricalLossSystemRhs ω x u
  have hPSD := empiricalLossSystemMatrix_posSemidef hlam heta hγ ω x
  rw [isEmpiricalLossMinimizer_iff]
  constructor
  · intro hmin
    set r : Fin 2 × Fin K → ℂ := A *ᵥ betaPairVec β - b
    set a : ℝ := (star r ⬝ᵥ (A *ᵥ r)).re; set c : ℝ := (star r ⬝ᵥ r).re
    have ha : 0 ≤ a := hPSD.re_dotProduct_nonneg r
    have hc_eq : c = ∑ p : Fin 2 × Fin K, ‖r p‖ ^ 2 := by
      simp only [c, dotProduct, Pi.star_apply, Complex.re_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by rw [star_mul_self_eq_norm_sq, Complex.ofReal_re]
    have hc : 0 ≤ c := hc_eq ▸ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hpoly : ∀ t : ℝ, 0 ≤ a * t ^ 2 - 2 * c * t := fun t ↦ by
      have ht := sub_nonneg.mpr (hmin (ofBetaPairVec (betaPairVec β + (-t : ℂ) • r)))
      have hst : star ((-t : ℂ) • r) = (-t : ℂ) • star r := by ext p; simp [Complex.conj_ofReal]
      have hquad : (star ((-t : ℂ) • r) ⬝ᵥ (A *ᵥ ((-t : ℂ) • r))).re = a * t ^ 2 := by
        rw [hst, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
          ← mul_assoc, show (-t : ℂ) * (-t : ℂ) = ((t ^ 2 : ℝ) : ℂ) by push_cast; ring,
          Complex.re_ofReal_mul, mul_comm]
      have hlin : (star ((-t : ℂ) • r) ⬝ᵥ r).re = -t * c := by
        rw [hst, smul_dotProduct, smul_eq_mul, ← Complex.ofReal_neg, Complex.re_ofReal_mul]
      rw [empiricalLoss_diff_eq heta ω x u β ((-t : ℂ) • r), hquad, hlin] at ht; linarith
    have hc_le : c ≤ 0 := by
      by_contra hpos; push Not at hpos
      have ht := hpoly (c / (a + 1)); have ha1 : 0 < a + 1 := by linarith
      rw [show a * (c / (a + 1)) ^ 2 - 2 * c * (c / (a + 1)) =
          -(c ^ 2 * (a + 2) / (a + 1) ^ 2) by field_simp; ring] at ht
      exact absurd ht (not_le_of_gt (neg_lt_zero.mpr
        (div_pos (mul_pos (sq_pos_of_pos hpos) (by linarith)) (sq_pos_of_pos ha1))))
    have hc0 : c = 0 := le_antisymm hc_le hc
    rw [hc_eq, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _] at hc0
    exact sub_eq_zero.mp (funext fun p ↦
      norm_eq_zero.mp (sq_eq_zero_iff.mp (hc0 p (Finset.mem_univ p))))
  · intro hsol β'
    rw [show β' = ofBetaPairVec (betaPairVec β + (betaPairVec β' - betaPairVec β)) by simp,
      ← sub_nonneg, empiricalLoss_diff_eq heta ω x u β, hsol, sub_self, dotProduct_zero,
      Complex.zero_re, mul_zero, add_zero]
    exact hPSD.re_dotProduct_nonneg _

/-- Any global minimizer of `empiricalLoss` when `0 < lam`, `0 ≤ eta`, and `0 ≤ γ` is given
explicitly by `A⁻¹ *ᵥ b`. -/
theorem empiricalLossMinimizer_eq_inv_mulVec {N K : ℕ} {lam eta γ : ℝ}
    (hlam : 0 < lam) (heta : 0 ≤ eta) (hγ : 0 ≤ γ)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (x u : Fin N → EuclideanSpace ℝ (Fin 2))
    (β : Fin K → EuclideanSpace ℂ (Fin 2))
    (hmin : IsEmpiricalLossMinimizer lam eta γ ω x u β) :
    betaPairVec β =
      (empiricalLossSystemMatrix lam eta γ ω x)⁻¹ *ᵥ empiricalLossSystemRhs ω x u := by
  have hsol := (isEmpiricalLossMinimizer_iff_solves_system hlam.le heta hγ ω x u β).mp hmin
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (empiricalLossSystemMatrix_posDef hlam heta hγ ω x).isUnit
  rw [← Matrix.one_mulVec (betaPairVec β), ← Matrix.nonsing_inv_mul _ hdet,
    ← Matrix.mulVec_mulVec, hsol]

/-- Existence and uniqueness of the global minimizer of `empiricalLoss` whenever `0 < lam`,
`0 ≤ eta`, and `0 ≤ γ`. -/
theorem existsUnique_empiricalLossMinimizer {N K : ℕ} {lam eta γ : ℝ}
    (hlam : 0 < lam) (heta : 0 ≤ eta) (hγ : 0 ≤ γ)
    (ω : Fin K → EuclideanSpace ℝ (Fin 2)) (x u : Fin N → EuclideanSpace ℝ (Fin 2)) :
    ∃! β : Fin K → EuclideanSpace ℂ (Fin 2), IsEmpiricalLossMinimizer lam eta γ ω x u β := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp
    (empiricalLossSystemMatrix_posDef hlam heta hγ ω x).isUnit
  refine ⟨ofBetaPairVec ((empiricalLossSystemMatrix lam eta γ ω x)⁻¹ *ᵥ
      empiricalLossSystemRhs ω x u), ?_, fun β hβ ↦ ?_⟩
  · dsimp only
    rw [isEmpiricalLossMinimizer_iff_solves_system hlam.le heta hγ ω x u,
      betaPairVec_ofBetaPairVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mulVec]
  · rw [← ofBetaPairVec_betaPairVec β,
      empiricalLossMinimizer_eq_inv_mulVec hlam heta hγ ω x u β hβ]

end EmpiricalLossLinearSystem

end Papers.arxiv_2102_02365
