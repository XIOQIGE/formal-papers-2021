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

public import Papers.arxiv_2112_09959.RiskMeasureFamilies

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Parameter Independence and Non-Negativity of the Standard Risk Coefficient

Formalization of Proposition 4 (`proposition:alpha`), inner Chebyshev risk evaluation for linear
losses, and Proposition 5 (`prop:alpha:positive`) from Sections 4.1–4.2 and Appendix C of Nguyen,
Shafiee, Filipović, and Kuhn, *"Mean-Covariance Robust Risk Measurement"* (`arXiv:2112.09959v3`),
proved under standard Lean axioms.

## Main declarations

- `image_structuredChebyshevSet_eq_intrinsicStandardRiskSet`: exact equality of the standardized
  Chebyshev risk set at `(μ, S₀, w)` with `intrinsicStandardRiskSet S R` when `0 < ⟪w, S₀ w⟫`.
- `standardRiskCoeff_eq_intrinsic`, `standardRiskCoeff_indep`: parameter independence of `α`
  (`proposition:alpha`).
- `sSup_linear_structuredChebyshevSet`: inner Chebyshev maximization `-⟪μ, w⟫ + α √⟪w, S₀ w⟫`.
- `standardRiskCoeff_nonneg_of_coherent`, `standardRiskCoeff_nonneg_of_coherent_of_stable`,
  `intrinsicStandardRiskCoeff_nonneg_of_coherent`: non-negativity of `α` for coherent
  law-invariant risk measures (`prop:alpha:positive`).

## Source correspondence

- `proposition:alpha` (`arxiv.tex:632–634, 1850–1875`):
  `image_structuredChebyshevSet_eq_intrinsicStandardRiskSet`, `standardRiskCoeff_eq_intrinsic`,
  `standardRiskCoeff_indep`.
- `theorem:meanstd` inner maximization (`arxiv.tex:1879–1885`):
  `sSup_linear_structuredChebyshevSet`.
- `prop:alpha:positive` (`arxiv.tex:652–655, 1953–1962`):
  `standardRiskCoeff_nonneg_of_coherent`, `standardRiskCoeff_nonneg_of_coherent_of_stable`,
  `intrinsicStandardRiskCoeff_nonneg_of_coherent`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set
open scoped ENNReal InnerProductSpace MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2112_09959

section StandardRiskCoeffIndep

variable {n : ℕ}

lemma integral_id_map_affine_of_mem_M2 {Q₁ : Measure (EuclideanSpace ℝ (Fin n))}
    (h₁ : Q₁ ∈ M2 n) (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    ∫ x, x ∂(Q₁.map (fun x ↦ A.toEuclideanLin x + b)) =
      A.toEuclideanLin (∫ x, x ∂Q₁) + b := by
  have _ := h₁.1
  have hmeas : AEMeasurable (fun x : EuclideanSpace ℝ (Fin n) ↦ A.toEuclideanLin x + b) Q₁ :=
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
      A.toEuclideanLin x + b).aemeasurable
  change ∫ x, id x ∂(Q₁.map (fun x ↦ A.toEuclideanLin x + b)) = _
  rw [integral_map hmeas continuous_id.aestronglyMeasurable]
  dsimp only [id_eq]
  have hint1 : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ A.toEuclideanLin x) Q₁ :=
    (A.toEuclideanLin.toContinuousLinearMap.comp_memLp' h₁.2).integrable one_le_two
  rw [integral_add hint1 (integrable_const b), integral_const, probReal_univ, one_smul]
  congr 1
  exact A.toEuclideanLin.toContinuousLinearMap.integral_comp_comm (integrable_id_of_mem_M2 h₁)

lemma covMatrix_map_affine_of_mem_M2 {Q₁ : Measure (EuclideanSpace ℝ (Fin n))}
    (h₁ : Q₁ ∈ M2 n) (A : Matrix (Fin n) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin n)) :
    TauCeti.covMatrix (Q₁.map (fun x ↦ A.toEuclideanLin x + b)) =
      A * TauCeti.covMatrix Q₁ * Aᵀ := by
  have _ := h₁.1
  let L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    A.toEuclideanLin.toContinuousLinearMap
  have hcomp : Q₁.map (fun x ↦ A.toEuclideanLin x + b) =
      (Q₁.map L).map (fun y ↦ b + y) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1; ext x; exact add_comm _ _
  have hQ₂ : Q₁.map (fun x ↦ A.toEuclideanLin x + b) ∈ M2 n := affine_map_mem_M2 h₁ A b
  have _ := hQ₂.1
  have _ : IsProbabilityMeasure (Q₁.map L) := isProb_map_meas_of_prob (by fun_prop)
  ext i j
  let ei : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single i (1 : ℝ))
  let ej : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have hbilin : ∀ (M : Matrix (Fin n) (Fin n) ℝ), ⟪ei, M.toEuclideanLin ej⟫ = M i j := fun M ↦ by
    simp [ei, ej, PiLp.inner_apply, Matrix.toLpLin_apply]
  rw [← hbilin (TauCeti.covMatrix _), ← TauCeti.covarianceBilin_eq_covMatrix _ hQ₂.2 ei ej,
    hcomp, covarianceBilin_map_const_add, covarianceBilin_map h₁.2 L ei ej,
    TauCeti.covarianceBilin_eq_covMatrix Q₁ h₁.2]
  have hadj : ∀ v : EuclideanSpace ℝ (Fin n), L.adjoint v = Aᵀ.toEuclideanLin v := fun v ↦ by
    have h1 := Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
    rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h1
    exact congrArg (fun f : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) ↦ f v) h1.symm
  rw [hadj ei, hadj ej, ← hbilin (A * TauCeti.covMatrix Q₁ * Aᵀ),
    Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same, LinearMap.comp_apply, LinearMap.comp_apply,
    ← Matrix.conjTranspose_eq_transpose_of_trivial A,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

private lemma integral_id_conv {Q₁ Q₂ : Measure (EuclideanSpace ℝ (Fin n))}
    (h₁ : Q₁ ∈ M2 n) (h₂ : Q₂ ∈ M2 n) :
    ∫ z, z ∂((Q₁.prod Q₂).map (fun p ↦ p.1 + p.2)) = ∫ x, x ∂Q₁ + ∫ y, y ∂Q₂ := by
  have _ := h₁.1
  have _ := h₂.1
  have hadd : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      p.1 + p.2) := (by fun_prop : Continuous _).measurable
  change ∫ z, id z ∂((Q₁.prod Q₂).map (fun p ↦ p.1 + p.2)) = _
  rw [integral_map hadd.aemeasurable continuous_id.aestronglyMeasurable]
  dsimp only [id_eq]
  have hp1 : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ p.1)
      (Q₁.prod Q₂) :=
    (h₁.2.comp_measurePreserving
      (MeasureTheory.measurePreserving_fst (μ := Q₁) (ν := Q₂))).integrable one_le_two
  have hp2 : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ p.2)
      (Q₁.prod Q₂) :=
    (h₂.2.comp_measurePreserving
      (MeasureTheory.measurePreserving_snd (μ := Q₁) (ν := Q₂))).integrable one_le_two
  rw [integral_add hp1 hp2]
  congr 1
  · have hfst := (MeasureTheory.measurePreserving_fst (μ := Q₁) (ν := Q₂)).map_eq
    conv_rhs => rw [← hfst]
    exact (integral_map measurable_fst.aemeasurable continuous_id.aestronglyMeasurable).symm
  · have hsnd := (MeasureTheory.measurePreserving_snd (μ := Q₁) (ν := Q₂)).map_eq
    conv_rhs => rw [← hsnd]
    exact (integral_map measurable_snd.aemeasurable continuous_id.aestronglyMeasurable).symm

private lemma covMatrix_conv {Q₁ Q₂ : Measure (EuclideanSpace ℝ (Fin n))}
    (h₁ : Q₁ ∈ M2 n) (h₂ : Q₂ ∈ M2 n) :
    TauCeti.covMatrix ((Q₁.prod Q₂).map (fun p ↦ p.1 + p.2)) =
      TauCeti.covMatrix Q₁ + TauCeti.covMatrix Q₂ := by
  have _ := h₁.1
  have _ := h₂.1
  let Q := (Q₁.prod Q₂).map (fun p ↦ p.1 + p.2)
  have hQ : Q ∈ M2 n := conv_mem_M2_of_mem_M2 h₁ h₂
  have _ := hQ.1
  have hmean : ∫ z, z ∂Q = ∫ x, x ∂Q₁ + ∫ y, y ∂Q₂ := integral_id_conv h₁ h₂
  have hadd : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      p.1 + p.2) := (by fun_prop : Continuous _).measurable
  have hm1 : ∀ k : Fin n, ∫ x, x k ∂Q₁ = (∫ x, x ∂Q₁) k := fun k ↦
    (eval_integral_piLp (q := 2) (fun r ↦ (memLp_coord_of_mem_M2 h₁.2 r).integrable one_le_two)
      k).symm
  have hm2 : ∀ k : Fin n, ∫ y, y k ∂Q₂ = (∫ y, y ∂Q₂) k := fun k ↦
    (eval_integral_piLp (q := 2) (fun r ↦ (memLp_coord_of_mem_M2 h₂.2 r).integrable one_le_two)
      k).symm
  have hmQ : ∀ k : Fin n, ∫ z, z k ∂Q = (∫ x, x ∂Q₁) k + (∫ y, y ∂Q₂) k := fun k ↦ by
    have hk := (eval_integral_piLp (q := 2)
      (fun r ↦ (memLp_coord_of_mem_M2 hQ.2 r).integrable one_le_two) k).symm
    rw [hk, hmean, PiLp.add_apply]
  set m₁ := ∫ x, x ∂Q₁
  set m₂ := ∫ y, y ∂Q₂
  ext i j
  rw [Matrix.add_apply, TauCeti.covMatrix_apply, TauCeti.covMatrix_apply, TauCeti.covMatrix_apply,
    covariance, covariance, covariance, hmQ i, hmQ j, hm1 i, hm1 j, hm2 i, hm2 j]
  have hfun : AEMeasurable (fun z : EuclideanSpace ℝ (Fin n) ↦
      (z i - (m₁ i + m₂ i)) * (z j - (m₁ j + m₂ j))) Q := by fun_prop
  rw [integral_map hadd.aemeasurable hfun.aestronglyMeasurable]
  let f₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ x i - m₁ i
  let g₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ x j - m₁ j
  let f₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ y i - m₂ i
  let g₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ y j - m₂ j
  have hpt : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ((p.1 + p.2) i - (m₁ i + m₂ i)) * ((p.1 + p.2) j - (m₁ j + m₂ j))) =
      fun p ↦ (f₁ p.1 * g₁ p.1 + f₂ p.2 * g₂ p.2) +
        (f₁ p.1 * g₂ p.2 + g₁ p.1 * f₂ p.2) := by
    ext p; simp only [PiLp.add_apply, f₁, g₁, f₂, g₂]; ring
  simp_rw [hpt]
  have hf1_lp : MemLp f₁ 2 Q₁ := (memLp_coord_of_mem_M2 h₁.2 i).sub (memLp_const _)
  have hg1_lp : MemLp g₁ 2 Q₁ := (memLp_coord_of_mem_M2 h₁.2 j).sub (memLp_const _)
  have hf2_lp : MemLp f₂ 2 Q₂ := (memLp_coord_of_mem_M2 h₂.2 i).sub (memLp_const _)
  have hg2_lp : MemLp g₂ 2 Q₂ := (memLp_coord_of_mem_M2 h₂.2 j).sub (memLp_const _)
  have hi11_base : Integrable (fun x ↦ f₁ x * g₁ x) Q₁ := hf1_lp.integrable_mul hg1_lp
  have hi22_base : Integrable (fun y ↦ f₂ y * g₂ y) Q₂ := hf2_lp.integrable_mul hg2_lp
  have hi11 : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      f₁ p.1 * g₁ p.1) (Q₁.prod Q₂) :=
    (MeasureTheory.measurePreserving_fst (μ := Q₁) (ν := Q₂)).integrable_comp_of_integrable
      hi11_base
  have hi22 : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      f₂ p.2 * g₂ p.2) (Q₁.prod Q₂) :=
    (MeasureTheory.measurePreserving_snd (μ := Q₁) (ν := Q₂)).integrable_comp_of_integrable
      hi22_base
  have hi12 : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      f₁ p.1 * g₂ p.2) (Q₁.prod Q₂) :=
    Integrable.mul_prod (hf1_lp.integrable one_le_two) (hg2_lp.integrable one_le_two)
  have hi21 : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      g₁ p.1 * f₂ p.2) (Q₁.prod Q₂) :=
    Integrable.mul_prod (hg1_lp.integrable one_le_two) (hf2_lp.integrable one_le_two)
  have h11_int : ∫ p, f₁ p.1 * g₁ p.1 ∂(Q₁.prod Q₂) = ∫ x, f₁ x * g₁ x ∂Q₁ := by
    have hfst := (MeasureTheory.measurePreserving_fst (μ := Q₁) (ν := Q₂)).map_eq
    conv_rhs => rw [← hfst]
    exact (integral_map measurable_fst.aemeasurable (by
      rw [hfst]; exact hi11_base.aestronglyMeasurable)).symm
  have h22_int : ∫ p, f₂ p.2 * g₂ p.2 ∂(Q₁.prod Q₂) = ∫ y, f₂ y * g₂ y ∂Q₂ := by
    have hsnd := (MeasureTheory.measurePreserving_snd (μ := Q₁) (ν := Q₂)).map_eq
    conv_rhs => rw [← hsnd]
    exact (integral_map measurable_snd.aemeasurable (by
      rw [hsnd]; exact hi22_base.aestronglyMeasurable)).symm
  have hadd1 := integral_add (hi11.add hi22) (hi12.add hi21)
  have hadd2 := integral_add hi11 hi22
  have hadd3 := integral_add hi12 hi21
  dsimp only [Pi.add_apply] at hadd1 hadd2 hadd3
  rw [hadd1, hadd2, hadd3, h11_int, h22_int, integral_prod_mul f₁ g₂, integral_prod_mul g₁ f₂]
  have hz1 : ∫ x, f₁ x ∂Q₁ = 0 := by
    simp only [f₁]
    rw [integral_sub ((memLp_coord_of_mem_M2 h₁.2 i).integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, hm1 i, sub_self]
  have hz2 : ∫ y, f₂ y ∂Q₂ = 0 := by
    simp only [f₂]
    rw [integral_sub ((memLp_coord_of_mem_M2 h₂.2 i).integrable one_le_two) (integrable_const _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, hm2 i, sub_self]
  rw [hz1, hz2, zero_mul, mul_zero, add_zero, add_zero]

private lemma integral_and_covMatrix_linear_comb {Q₁ Q₂ : Measure (EuclideanSpace ℝ (Fin n))}
    (h₁ : Q₁ ∈ M2 n) (h₂ : Q₂ ∈ M2 n) (A₁ A₂ : Matrix (Fin n) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin n)) :
    let Q := (Q₁.prod Q₂).map (fun p ↦ A₁.toEuclideanLin p.1 + A₂.toEuclideanLin p.2 + b)
    ∫ z, z ∂Q = A₁.toEuclideanLin (∫ x, x ∂Q₁) + A₂.toEuclideanLin (∫ y, y ∂Q₂) + b ∧
      TauCeti.covMatrix Q =
        A₁ * TauCeti.covMatrix Q₁ * A₁ᵀ + A₂ * TauCeti.covMatrix Q₂ * A₂ᵀ := by
  have _ := h₂.1
  let f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ A₁.toEuclideanLin x + b
  let f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y ↦ A₂.toEuclideanLin y + 0
  have hf₁ : Measurable f₁ := (by fun_prop : Continuous f₁).measurable
  have hf₂ : Measurable f₂ := (by fun_prop : Continuous f₂).measurable
  have hQeq : (Q₁.prod Q₂).map (fun p ↦ A₁.toEuclideanLin p.1 + A₂.toEuclideanLin p.2 + b) =
      ((Q₁.map f₁).prod (Q₂.map f₂)).map (fun p ↦ p.1 + p.2) := by
    rw [Measure.map_prod_map Q₁ Q₂ hf₁ hf₂, Measure.map_map (by fun_prop) (hf₁.prodMap hf₂)]
    congr 1; ext p i
    simp only [Function.comp_apply, Prod.map_fst, Prod.map_snd, f₁, f₂, add_zero, PiLp.add_apply]
    ring
  have hM1 : Q₁.map f₁ ∈ M2 n := affine_map_mem_M2 h₁ A₁ b
  have hM2 : Q₂.map f₂ ∈ M2 n := affine_map_mem_M2 h₂ A₂ 0
  refine ⟨?_, ?_⟩
  · rw [hQeq, integral_id_conv hM1 hM2, integral_id_map_affine_of_mem_M2 h₁ A₁ b,
      integral_id_map_affine_of_mem_M2 h₂ A₂ 0, add_zero]; abel
  · rw [hQeq, covMatrix_conv hM1 hM2, covMatrix_map_affine_of_mem_M2 h₁ A₁ b,
      covMatrix_map_affine_of_mem_M2 h₂ A₂ 0]

private lemma exists_mem_structuredChebyshevSet_zero_one
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hS : IsStableAmbiguitySet S)
    (hQ₀ : ∃ Q₀ ∈ S, TauCeti.covMatrix Q₀ ≠ 0) :
    ∃ D₂, D₂ ∈ structuredChebyshevSet S 0 (1 : Matrix (Fin n) (Fin n) ℝ) := by
  rcases hQ₀ with ⟨Q₀, hQ₀S, hcov_ne⟩
  have hQ₀M2 : Q₀ ∈ M2 n := hS.subset_M2 hQ₀S
  let C₀ := TauCeti.covMatrix Q₀
  have hC₀ : C₀.PosSemidef := posSemidef_covMatrix_of_mem_M2 hQ₀M2
  have hex_pos : ∃ u : EuclideanSpace ℝ (Fin n), 0 < ⟪u, C₀.toEuclideanLin u⟫ := by
    by_contra! hall
    have hzero_quad : ∀ u : EuclideanSpace ℝ (Fin n), ⟪u, C₀.toEuclideanLin u⟫ = 0 := fun u ↦ by
      have hv := hC₀.dotProduct_mulVec_nonneg u.ofLp
      have hge : 0 ≤ ⟪u, C₀.toEuclideanLin u⟫ := by
        simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
          Matrix.mulVec, dotProduct, star_trivial, Finset.mul_sum, mul_comm, mul_left_comm,
          mul_assoc] using hv
      exact le_antisymm (hall u) hge
    apply hcov_ne
    ext i j
    have hij_sym : C₀ j i = C₀ i j := (congrFun (congrFun hC₀.isHermitian.eq j) i).symm
    let e_i : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single i (1 : ℝ))
    let e_j : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single j (1 : ℝ))
    have hii : C₀ i i = 0 := by
      simpa [e_i, PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using
        hzero_quad e_i
    have hjj : C₀ j j = 0 := by
      simpa [e_j, PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using
        hzero_quad e_j
    by_cases h_eq : i = j
    · subst h_eq; exact hii
    · have hsum := hzero_quad (e_i + e_j)
      simp only [e_i, e_j, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.add_apply,
        Pi.single_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_add, mul_ite,
        mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] at hsum
      rw [hii, hjj, hij_sym] at hsum; change C₀ i j = 0; linarith
  rcases hex_pos with ⟨u₀, hu₀⟩
  let s₀ := Real.sqrt ⟪u₀, C₀.toEuclideanLin u₀⟫
  have hs₀ : 0 < s₀ := Real.sqrt_pos.mpr hu₀
  let v₀ : EuclideanSpace ℝ (Fin n) := (1 / s₀) • u₀
  have hv₀ : ⟪v₀, C₀.toEuclideanLin v₀⟫ = 1 := by
    simp only [v₀, map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
    have hsq : s₀ ^ 2 = ⟪u₀, C₀.toEuclideanLin u₀⟫ := Real.sq_sqrt hu₀.le
    field_simp [hs₀.ne']; linarith
  let Q₁ := Q₀.map (fun x ↦ (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x + (-∫ y, y ∂Q₀))
  have hQ₁S : Q₁ ∈ S := hS.map_affine hQ₀S 1 (-∫ y, y ∂Q₀)
  have hQ₁_mean : ∫ x, x ∂Q₁ = 0 := by
    rw [integral_id_map_affine_of_mem_M2 hQ₀M2 1 (-∫ y, y ∂Q₀), Matrix.toLpLin_one,
      LinearMap.id_apply, add_neg_cancel]
  have hQ₁_cov : TauCeti.covMatrix Q₁ = C₀ := by
    rw [covMatrix_map_affine_of_mem_M2 hQ₀M2 1 (-∫ y, y ∂Q₀), Matrix.transpose_one,
      Matrix.one_mul, Matrix.mul_one]
  have hind : ∀ k : ℕ, k ≤ n →
      ∃ D, D ∈ S ∧ ∫ x, x ∂D = 0 ∧
        TauCeti.covMatrix D = Matrix.diagonal (fun i : Fin n ↦ if (i : ℕ) < k then 1 else 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      let D₀ := Q₁.map (fun x ↦ (0 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x + 0)
      refine ⟨D₀, hS.map_affine hQ₁S 0 0, ?_, ?_⟩
      · rw [integral_id_map_affine_of_mem_M2 (hS.subset_M2 hQ₁S) 0 0, hQ₁_mean, map_zero, add_zero]
      · rw [covMatrix_map_affine_of_mem_M2 (hS.subset_M2 hQ₁S) 0 0, Matrix.zero_mul,
          Matrix.zero_mul]
        ext i j; simp [Matrix.diagonal]
    | succ k ih =>
      intro hk
      obtain ⟨Dk, hDkS, hDk_m, hDk_c⟩ := ih (Nat.le_of_succ_le hk)
      let j₀ : Fin n := ⟨k, hk⟩
      let Ej : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun r s ↦ if r = j₀ then v₀ s else 0
      let Dnext := (Dk.prod Q₁).map (fun p ↦
        (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin p.1 + Ej.toEuclideanLin p.2 + 0)
      obtain ⟨hm_next, hc_next⟩ :=
        integral_and_covMatrix_linear_comb (hS.subset_M2 hDkS) (hS.subset_M2 hQ₁S) 1 Ej 0
      refine ⟨Dnext, hS.map_linear_comb hDkS hQ₁S 1 Ej 0, ?_, ?_⟩
      · rw [hm_next, hDk_m, hQ₁_mean, map_zero, map_zero, add_zero, add_zero]
      · rw [hc_next, hDk_c, hQ₁_cov, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]
        have hEj : Ej * C₀ * Ejᵀ = Matrix.diagonal (fun i : Fin n ↦ if i = j₀ then 1 else 0) := by
          ext r c
          simp only [Matrix.mul_apply, Ej, Matrix.of_apply, Matrix.transpose_apply,
            Matrix.diagonal_apply]
          by_cases hr : r = j₀
          · subst hr
            by_cases hc : c = j₀
            · subst hc; simp only [↓reduceIte]
              calc ∑ x, (∑ y, v₀ y * C₀ y x) * v₀ x
                  = ∑ y, v₀ y * ∑ x, C₀ y x * v₀ x := by
                      simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
                      exact Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
                _ = ⟪v₀, C₀.toEuclideanLin v₀⟫ := by
                      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
                        Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
                _ = 1 := hv₀
            · simp [hc, Ne.symm hc]
          · simp [hr]
        rw [hEj]; ext r c
        by_cases hrc : r = c
        · subst hrc; simp only [Matrix.add_apply, Matrix.diagonal_apply_eq]
          have hj0_val : (j₀ : ℕ) = k := rfl
          by_cases hlt : (r : ℕ) < k
          · have hne : r ≠ j₀ := fun h ↦ by rw [h, hj0_val] at hlt; exact lt_irrefl k hlt
            simp [hlt, hne, Nat.lt_succ_of_lt hlt]
          · by_cases heq : r = j₀
            · subst heq; simp [hlt, show (j₀ : ℕ) < k + 1 from hj0_val ▸ Nat.lt_succ_self k]
            · have hne_nat : (r : ℕ) ≠ k := fun h ↦ heq (Fin.ext h)
              simp [hlt, heq, show ¬ ((r : ℕ) < k + 1) by omega]
        · simp [Matrix.diagonal_apply_ne _ hrc]
  obtain ⟨Dn, hDnS, hDn_m, hDn_c⟩ := hind n le_rfl
  refine ⟨Dn, hDnS, hDn_m, ?_⟩
  rw [hDn_c]; ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [hij]

lemma nonempty_structuredChebyshevSet_of_stable
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hS : IsStableAmbiguitySet S)
    (hQ₀ : ∃ Q₀ ∈ S, TauCeti.covMatrix Q₀ ≠ 0)
    (μ : EuclideanSpace ℝ (Fin n)) {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef) :
    (structuredChebyshevSet S μ S₀).Nonempty := by
  obtain ⟨D₂, hD₂S, hD₂_m, hD₂_c⟩ := exists_mem_structuredChebyshevSet_zero_one hS hQ₀
  have hD₂M2 : D₂ ∈ M2 n := hS.subset_M2 hD₂S
  let L := CFC.sqrt S₀
  have hLt : Lᵀ = L := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S₀)).isHermitian.eq
  let Q := D₂.map (fun x ↦ L.toEuclideanLin x + μ)
  refine ⟨Q, hS.map_affine hD₂S L μ, ?_, ?_⟩
  · rw [integral_id_map_affine_of_mem_M2 hD₂M2 L μ, hD₂_m, map_zero, zero_add]
  · rw [covMatrix_map_affine_of_mem_M2 hD₂M2 L μ, hD₂_c, Matrix.mul_one, hLt,
      CFC.sqrt_mul_sqrt_self S₀ hS₀.nonneg]

/-- Exact equality between the Chebyshev standardized linear risk set at `(μ, S₀, w)` and
`intrinsicStandardRiskSet S R` whenever `0 < ⟪w, S₀ w⟫` (`eq:cdf-families`). -/
theorem image_structuredChebyshevSet_eq_intrinsicStandardRiskSet
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hS : IsStableAmbiguitySet S)
    (hQ₀ : ∃ Q₀ ∈ S, TauCeti.covMatrix Q₀ ≠ 0)
    {R : Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hLaw : IsLawInvariantFamily (M2 n) R)
    (μ : EuclideanSpace ℝ (Fin n)) {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef)
    {w : EuclideanSpace ℝ (Fin n)} (hw : 0 < ⟪w, S₀.toEuclideanLin w⟫) :
    ((fun Q ↦ R Q (fun ξ ↦ -⟪w, ξ - μ⟫ / Real.sqrt ⟪w, S₀.toEuclideanLin w⟫)) ''
      structuredChebyshevSet S μ S₀) = intrinsicStandardRiskSet S R := by
  set s := Real.sqrt ⟪w, S₀.toEuclideanLin w⟫
  have hs : 0 < s := Real.sqrt_pos.mpr hw
  have hs_sq : s ^ 2 = ⟪w, S₀.toEuclideanLin w⟫ := Real.sq_sqrt hw.le
  obtain ⟨D₂, hD₂S, hD₂_m, hD₂_c⟩ := exists_mem_structuredChebyshevSet_zero_one hS hQ₀
  have hS₀_sym : S₀ᵀ = S₀ := hS₀.isHermitian.eq
  ext val
  simp only [mem_image, mem_structuredChebyshevSet_iff, mem_intrinsicStandardRiskSet_iff]
  constructor
  · rintro ⟨Q, ⟨hQS, hQm, hQc⟩, rfl⟩
    have hQM2 : Q ∈ M2 n := hS.subset_M2 hQS
    let D := Q.map (fun x ↦ (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x + (-μ))
    have hDS : D ∈ S := hS.map_affine hQS 1 (-μ)
    have hDM2 : D ∈ M2 n := hS.subset_M2 hDS
    have hDm : ∫ x, x ∂D = 0 := by
      rw [integral_id_map_affine_of_mem_M2 hQM2 1 (-μ), hQm, Matrix.toLpLin_one,
        LinearMap.id_apply, add_neg_cancel]
    have hDc : TauCeti.covMatrix D = S₀ := by
      rw [covMatrix_map_affine_of_mem_M2 hQM2 1 (-μ), hQc, Matrix.transpose_one,
        Matrix.one_mul, Matrix.mul_one]
    let v : EuclideanSpace ℝ (Fin n) := -(1 / s) • w
    have hv_m : ∫ x, ⟪v, x⟫ ∂D = 0 := by
      rw [integral_inner_eq_of_mem_M2 hDM2 v, hDm, inner_zero_right]
    have hv_sq : ∫ x, ⟪v, x⟫ ^ 2 ∂D = 1 := by
      have hsub : (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪v, x⟫ ^ 2) =
          fun x ↦ ⟪v, x - ∫ y, y ∂D⟫ ^ 2 := by rw [hDm]; ext x; simp
      rw [hsub, integral_inner_sub_sq_eq_of_mem_M2 hDM2 v, hDc]
      simp only [v, map_neg, map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply,
        star_trivial]
      field_simp [hs.ne']; linarith
    have hmap : Q.map (fun ξ ↦ -⟪w, ξ - μ⟫ / s) = D.map (fun x ↦ ⟪v, x⟫) := by
      dsimp only [D]
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1; ext ξ
      simp only [Function.comp_apply, Matrix.toLpLin_one, LinearMap.id_apply, v,
        inner_smul_left, starRingEnd_apply, star_trivial]
      rw [show ξ + -μ = ξ - μ by abel]; ring
    exact ⟨D, v, hDS, hv_m, hv_sq, hLaw Q hQM2 D hDM2 _ _ (by fun_prop) (by fun_prop) hmap⟩
  · rintro ⟨D₁, v, hD₁S, hv_m, hv_sq, rfl⟩
    have hD₁M2 : D₁ ∈ M2 n := hS.subset_M2 hD₁S
    have hD₂M2 : D₂ ∈ M2 n := hS.subset_M2 hD₂S
    have _ : IsProbabilityMeasure D₂ := hD₂M2.1
    let u_w : EuclideanSpace ℝ (Fin n) := S₀.toEuclideanLin w
    let A₁ : Matrix (Fin n) (Fin n) ℝ := -(1 / s) • Matrix.vecMulVec u_w.ofLp v.ofLp
    let P_proj : Matrix (Fin n) (Fin n) ℝ := 1 - (1 / s ^ 2) • Matrix.vecMulVec u_w.ofLp w.ofLp
    let A₂ : Matrix (Fin n) (Fin n) ℝ := P_proj * CFC.sqrt S₀
    let Q := (D₁.prod D₂).map (fun p ↦ A₁.toEuclideanLin p.1 + A₂.toEuclideanLin p.2 + μ)
    have hQS : Q ∈ S := hS.map_linear_comb hD₁S hD₂S A₁ A₂ μ
    have hQM2 : Q ∈ M2 n := hS.subset_M2 hQS
    obtain ⟨hQm_raw, hQc_raw⟩ := integral_and_covMatrix_linear_comb hD₁M2 hD₂M2 A₁ A₂ μ
    have hA₁_apply : ∀ x : EuclideanSpace ℝ (Fin n),
        A₁.toEuclideanLin x = -(⟪v, x⟫ / s) • u_w := fun x ↦ by
      ext i
      simp only [A₁, PiLp.smul_apply, smul_eq_mul, Matrix.toLpLin_apply, Matrix.smul_mulVec,
        Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.smul_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial]
      calc -(1 / s) * ∑ k, u_w.ofLp i * v.ofLp k * x.ofLp k
          = -(1 / s) * (u_w.ofLp i * ∑ k, x.ofLp k * v.ofLp k) := by
              congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        _ = -((∑ k, x.ofLp k * v.ofLp k) / s) * u_w.ofLp i := by ring
    have hQm : ∫ z, z ∂Q = μ := by
      have hv_m' : ⟪v, ∫ x, x ∂D₁⟫ = 0 := by rwa [← integral_inner_eq_of_mem_M2 hD₁M2 v]
      rw [hQm_raw, hA₁_apply (∫ x, x ∂D₁), hv_m', zero_div, neg_zero, zero_smul,
        hD₂_m, map_zero, zero_add, zero_add]
    have hv_cov : ⟪v, (TauCeti.covMatrix D₁).toEuclideanLin v⟫ = 1 := by
      have hv_m' : ⟪v, ∫ x, x ∂D₁⟫ = 0 := by rwa [← integral_inner_eq_of_mem_M2 hD₁M2 v]
      have hfn : (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪v, x - ∫ y, y ∂D₁⟫ ^ 2) =
          fun x ↦ ⟪v, x⟫ ^ 2 := by ext x; rw [inner_sub_right, hv_m', sub_zero]
      rw [← integral_inner_sub_sq_eq_of_mem_M2 hD₁M2 v, hfn, hv_sq]
    have hQc : TauCeti.covMatrix Q = S₀ := by
      rw [hQc_raw, hD₂_c, Matrix.mul_one]
      let C₁ := TauCeti.covMatrix D₁
      have h1 : A₁ * C₁ * A₁ᵀ = (1 / s ^ 2) • Matrix.vecMulVec u_w.ofLp u_w.ofLp := by
        have hvc : ∑ a, ∑ b, v.ofLp a * C₁ a b * v.ofLp b = 1 := by
          calc ∑ a, ∑ b, v.ofLp a * C₁ a b * v.ofLp b
              = ⟪v, C₁.toEuclideanLin v⟫ := by
                  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
                    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
                  simp_rw [Finset.sum_mul]
                  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
            _ = 1 := hv_cov
        have hvmv : Matrix.vecMulVec u_w.ofLp v.ofLp * C₁ * (Matrix.vecMulVec u_w.ofLp v.ofLp)ᵀ =
            Matrix.vecMulVec u_w.ofLp u_w.ofLp := by
          ext i j
          simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.transpose_apply]
          calc ∑ x, (∑ a, u_w.ofLp i * v.ofLp a * C₁ a x) * (u_w.ofLp j * v.ofLp x)
              = (u_w.ofLp i * u_w.ofLp j) * (∑ a, ∑ b, v.ofLp a * C₁ a b * v.ofLp b) := by
                  rw [Finset.mul_sum]; simp_rw [Finset.sum_mul, Finset.mul_sum]
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
            _ = u_w.ofLp i * u_w.ofLp j := by rw [hvc, mul_one]
        dsimp only [A₁]
        rw [Matrix.smul_mul, Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul,
          smul_smul, hvmv]; congr 1; ring
      have h2 : A₂ * A₂ᵀ = S₀ - (1 / s ^ 2) • Matrix.vecMulVec u_w.ofLp u_w.ofLp := by
        have hsqrt_t : (CFC.sqrt S₀)ᵀ = CFC.sqrt S₀ := by
          simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
            (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S₀)).isHermitian.eq
        have hAA : A₂ * A₂ᵀ = P_proj * S₀ * P_projᵀ := by
          dsimp only [A₂]
          rw [Matrix.transpose_mul, hsqrt_t, Matrix.mul_assoc P_proj (CFC.sqrt S₀),
            ← Matrix.mul_assoc (CFC.sqrt S₀) (CFC.sqrt S₀) P_projᵀ,
            CFC.sqrt_mul_sqrt_self S₀ hS₀.nonneg, Matrix.mul_assoc]
        rw [hAA]
        have huw_coord : ∀ i, u_w.ofLp i = ∑ k, S₀ i k * w.ofLp k := fun i ↦ by
          simp [u_w, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
        have hw_S0 : ∀ j, ∑ k, w.ofLp k * S₀ k j = u_w.ofLp j := fun j ↦ by
          rw [huw_coord j]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hkj : S₀ k j = S₀ j k := by
            have := congrFun (congrFun hS₀_sym j) k
            simpa only [Matrix.transpose_apply] using this
          rw [hkj, mul_comm]
        have hws : ∑ k, w.ofLp k * u_w.ofLp k = s ^ 2 := by
          rw [hs_sq]; simp [u_w, PiLp.inner_apply, mul_comm]
        have hPS : P_proj * S₀ = S₀ - (1 / s ^ 2) • Matrix.vecMulVec u_w.ofLp u_w.ofLp := by
          dsimp only [P_proj]; rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]
          congr 2; ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
          rw [← hw_S0 j, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ mul_assoc _ _ _
        have hPt : P_projᵀ = 1 - (1 / s ^ 2) • Matrix.vecMulVec w.ofLp u_w.ofLp := by
          dsimp only [P_proj]
          rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul]
          congr 2; ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
        have hS0_uw : S₀ * Matrix.vecMulVec w.ofLp u_w.ofLp =
            Matrix.vecMulVec u_w.ofLp u_w.ofLp := by
          ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply]
          calc ∑ k, S₀ i k * (w.ofLp k * u_w.ofLp j)
              = (∑ k, S₀ i k * w.ofLp k) * u_w.ofLp j := by
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ (mul_assoc _ _ _).symm
            _ = u_w.ofLp i * u_w.ofLp j := by rw [← huw_coord i]
        have huw_uw : Matrix.vecMulVec u_w.ofLp u_w.ofLp * Matrix.vecMulVec w.ofLp u_w.ofLp =
            s ^ 2 • Matrix.vecMulVec u_w.ofLp u_w.ofLp := by
          ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply,
            smul_eq_mul]
          calc ∑ k, u_w.ofLp i * u_w.ofLp k * (w.ofLp k * u_w.ofLp j)
              = (∑ k, w.ofLp k * u_w.ofLp k) * (u_w.ofLp i * u_w.ofLp j) := by
                  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
            _ = s ^ 2 * (u_w.ofLp i * u_w.ofLp j) := by rw [hws]
        rw [hPS, hPt, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_smul, hS0_uw, huw_uw, smul_smul]
        ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        field_simp [hs.ne']; ring
      rw [h1, h2, add_sub_cancel]
    have hP_orth : ∀ z : EuclideanSpace ℝ (Fin n), ⟪w, P_proj.toEuclideanLin z⟫ = 0 := fun z ↦ by
      have h1 : P_proj.toEuclideanLin z = z - ((1 / s ^ 2) * ⟪w, z⟫) • u_w := by
        ext i
        simp only [P_proj, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Matrix.toLpLin_apply,
          Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, Matrix.mulVec, dotProduct,
          Matrix.vecMulVec_apply, Pi.sub_apply, Pi.smul_apply, PiLp.inner_apply,
          RCLike.inner_apply, conj_trivial]
        have hsum : ∑ k, u_w.ofLp i * w.ofLp k * z.ofLp k =
            u_w.ofLp i * ∑ k, z.ofLp k * w.ofLp k := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
        rw [hsum]; ring
      rw [h1, inner_sub_right, inner_smul_right, show ⟪w, u_w⟫ = s ^ 2 from hs_sq.symm]
      field_simp [hs.ne']; ring
    have hloss_eq : ((fun ξ : EuclideanSpace ℝ (Fin n) ↦ -⟪w, ξ - μ⟫ / s) ∘
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          A₁.toEuclideanLin p.1 + A₂.toEuclideanLin p.2 + μ)) =
        fun p ↦ ⟪v, p.1⟫ := by
      ext p; simp only [Function.comp_apply, add_sub_cancel_right]
      have hA₂p : ⟪w, A₂.toEuclideanLin p.2⟫ = 0 := by
        dsimp only [A₂]; rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]; exact hP_orth _
      rw [inner_add_right, hA₂p, add_zero, hA₁_apply p.1, inner_smul_right,
        show ⟪w, u_w⟫ = s ^ 2 from hs_sq.symm]
      field_simp [hs.ne']
    have hmap : Q.map (fun ξ ↦ -⟪w, ξ - μ⟫ / s) = D₁.map (fun x ↦ ⟪v, x⟫) := by
      dsimp only [Q]; rw [Measure.map_map (by fun_prop) (by fun_prop), hloss_eq]
      have hfst : D₁ = (D₁.prod D₂).map Prod.fst :=
        (MeasureTheory.measurePreserving_fst (μ := D₁) (ν := D₂)).map_eq.symm
      conv_rhs => rw [hfst]
      rw [Measure.map_map (by fun_prop) measurable_fst]; rfl
    exact ⟨Q, ⟨hQS, hQm, hQc⟩, hLaw Q hQM2 D₁ hD₁M2 _ _ (by fun_prop) (by fun_prop) hmap⟩

/-- **Proposition 4 (`proposition:alpha`) — Intrinsic formula for the standard risk coefficient**:
if `R` is law-invariant on `M2 n` and `S` is a stable ambiguity set containing a non-degenerate
distribution (`∃ Q₀ ∈ S, covMatrix Q₀ ≠ 0`), then `standardRiskCoeff S R μ S₀ w =
intrinsicStandardRiskCoeff S R` for all `μ ∈ ℝ^n`, `S₀ ∈ S_+^n`, and `w ∈ ℝ^n` with
`0 < ⟪w, S₀ w⟫`. -/
theorem standardRiskCoeff_eq_intrinsic
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hS : IsStableAmbiguitySet S)
    (hQ₀ : ∃ Q₀ ∈ S, TauCeti.covMatrix Q₀ ≠ 0)
    {R : Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hLaw : IsLawInvariantFamily (M2 n) R)
    (μ : EuclideanSpace ℝ (Fin n)) {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef)
    {w : EuclideanSpace ℝ (Fin n)} (hw : 0 < ⟪w, S₀.toEuclideanLin w⟫) :
    standardRiskCoeff S R μ S₀ w = intrinsicStandardRiskCoeff S R := by
  rw [standardRiskCoeff_def, intrinsicStandardRiskCoeff_def,
    image_structuredChebyshevSet_eq_intrinsicStandardRiskSet hS hQ₀ hLaw μ hS₀ hw]

/-- **Proposition 4 (`proposition:alpha`) — Parameter independence of `α`**:
under the assumptions of Proposition 4, `standardRiskCoeff S R μ₁ S₁ w₁ =
standardRiskCoeff S R μ₂ S₂ w₂` for any two admissible triples `(μ₁, S₁, w₁)` and
`(μ₂, S₂, w₂)`. -/
theorem standardRiskCoeff_indep
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hS : IsStableAmbiguitySet S)
    (hQ₀ : ∃ Q₀ ∈ S, TauCeti.covMatrix Q₀ ≠ 0)
    {R : Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hLaw : IsLawInvariantFamily (M2 n) R)
    (μ₁ : EuclideanSpace ℝ (Fin n)) {S₁ : Matrix (Fin n) (Fin n) ℝ} (hS₁ : S₁.PosSemidef)
    {w₁ : EuclideanSpace ℝ (Fin n)} (hw₁ : 0 < ⟪w₁, S₁.toEuclideanLin w₁⟫)
    (μ₂ : EuclideanSpace ℝ (Fin n)) {S₂ : Matrix (Fin n) (Fin n) ℝ} (hS₂ : S₂.PosSemidef)
    {w₂ : EuclideanSpace ℝ (Fin n)} (hw₂ : 0 < ⟪w₂, S₂.toEuclideanLin w₂⟫) :
    standardRiskCoeff S R μ₁ S₁ w₁ = standardRiskCoeff S R μ₂ S₂ w₂ := by
  rw [standardRiskCoeff_eq_intrinsic hS hQ₀ hLaw μ₁ hS₁ hw₁,
    standardRiskCoeff_eq_intrinsic hS hQ₀ hLaw μ₂ hS₂ hw₂]

lemma inner_posSemidef_nonneg_of_psd {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef)
    (w : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ⟪w, S₀.toEuclideanLin w⟫ := by
  have hv := hS₀.dotProduct_mulVec_nonneg w.ofLp
  simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct, star_trivial, Finset.mul_sum, mul_comm, mul_left_comm,
    mul_assoc] using hv

/-- Inner Chebyshev maximization for a linear loss `-⟪w, ξ⟫`: for every `μ ∈ ℝ^n`,
`S₀ ∈ S_+^n`, and `w ∈ ℝ^n`, the worst-case risk over `structuredChebyshevSet S μ S₀` equals
`-⟪μ, w⟫ + α * √⟪w, S₀ w⟫`. -/
theorem sSup_linear_structuredChebyshevSet
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hS : IsStableAmbiguitySet S)
    (hQ₀ : ∃ Q₀ ∈ S, TauCeti.covMatrix Q₀ ≠ 0)
    {R : Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hLaw : IsLawInvariantFamily (M2 n) R)
    (hR : ∀ Q ∈ S, IsTranslationInvariantRisk Q (R Q) ∧ IsPosHomogeneousRisk Q (R Q))
    (hbdd : BddAbove (intrinsicStandardRiskSet S R))
    (μ : EuclideanSpace ℝ (Fin n)) {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef)
    (w : EuclideanSpace ℝ (Fin n)) :
    sSup ((fun Q ↦ R Q (fun ξ ↦ -⟪w, ξ⟫)) '' structuredChebyshevSet S μ S₀) =
      -⟪μ, w⟫ + intrinsicStandardRiskCoeff S R * Real.sqrt ⟪w, S₀.toEuclideanLin w⟫ := by
  obtain ⟨Q_wit, hQ_wit⟩ := nonempty_structuredChebyshevSet_of_stable hS hQ₀ μ hS₀
  have hquad_nn : 0 ≤ ⟪w, S₀.toEuclideanLin w⟫ := inner_posSemidef_nonneg_of_psd hS₀ w
  rcases eq_or_lt_of_le hquad_nn with hzero | hpos
  · have hzero' : ⟪w, S₀.toEuclideanLin w⟫ = 0 := hzero.symm
    rw [hzero', Real.sqrt_zero, mul_zero, add_zero]
    have hconst : ∀ Q ∈ structuredChebyshevSet S μ S₀, R Q (fun ξ ↦ -⟪w, ξ⟫) = -⟪μ, w⟫ := by
      rintro Q ⟨hQS, hQm, hQc⟩
      have hQM2 : Q ∈ M2 n := hS.subset_M2 hQS
      have _ : IsProbabilityMeasure Q := hQM2.1
      have hint_sq : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ⟪w, ξ - μ⟫ ^ 2) Q := by
        have hlp : MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ⟪w, ξ - μ⟫) 2 Q := by
          have hfn : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ⟪w, ξ - μ⟫) =
              fun ξ ↦ ⟪w, ξ⟫ - ⟪w, μ⟫ := by ext ξ; rw [inner_sub_right]
          rw [hfn]
          exact ((innerSL ℝ w).comp_memLp' hQM2.2).sub (memLp_const _)
        have hmul_int : Integrable (fun ξ ↦ ⟪w, ξ - μ⟫ * ⟪w, ξ - μ⟫) Q := hlp.integrable_mul hlp
        simpa only [sq] using hmul_int
      have hint_zero : ∫ ξ, ⟪w, ξ - μ⟫ ^ 2 ∂Q = 0 := by
        have hm_eq := integral_inner_sub_sq_eq_of_mem_M2 hQM2 w
        rwa [hQm, hQc, hzero'] at hm_eq
      have hae_sq : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ⟪w, ξ - μ⟫ ^ 2) =ᵐ[Q] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hint_sq).mp hint_zero
      have hae_eq : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ -⟪w, ξ⟫) =ᵐ[Q] fun _ ↦ -⟪μ, w⟫ := by
        filter_upwards [hae_sq] with ξ hξ
        have h0 : ⟪w, ξ - μ⟫ = 0 := sq_eq_zero_iff.mp hξ
        rw [inner_sub_right] at h0
        linarith [real_inner_comm μ w]
      have hmap : Q.map (fun ξ ↦ -⟪w, ξ⟫) = Q.map (fun _ ↦ -⟪μ, w⟫) := Measure.map_congr hae_eq
      rw [hLaw Q hQM2 Q hQM2 _ _ (by fun_prop) measurable_const hmap]
      have htr := (hR Q hQS).1 (fun _ ↦ 0) (memLp_const _) (-⟪μ, w⟫)
      simp only [zero_add] at htr
      rw [htr, (hR Q hQS).2.map_zero, zero_add]
    have himg : ((fun Q ↦ R Q (fun ξ ↦ -⟪w, ξ⟫)) '' structuredChebyshevSet S μ S₀) =
        {-⟪μ, w⟫} := by
      ext y; simp only [mem_image, mem_singleton_iff]
      exact ⟨fun ⟨Q, hQ, hy⟩ ↦ hy ▸ hconst Q hQ, fun hy ↦ ⟨Q_wit, hQ_wit, hy ▸ hconst Q_wit hQ_wit⟩⟩
    rw [himg, csSup_singleton]
  · set s := Real.sqrt ⟪w, S₀.toEuclideanLin w⟫
    have hs : 0 < s := Real.sqrt_pos.mpr hpos
    have hpt : ∀ Q ∈ structuredChebyshevSet S μ S₀,
        R Q (fun ξ ↦ -⟪w, ξ⟫) = -⟪μ, w⟫ + s * R Q (fun ξ ↦ -⟪w, ξ - μ⟫ / s) := by
      rintro Q ⟨hQS, _, _⟩
      have hQM2 : Q ∈ M2 n := hS.subset_M2 hQS
      have _ : IsProbabilityMeasure Q := hQM2.1
      have hlp_std : MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦ -⟪w, ξ - μ⟫ / s) 2 Q := by
        have hpt_std : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ -⟪w, ξ - μ⟫ / s) =
            fun ξ ↦ (-s⁻¹) * (⟪w, ξ⟫ - ⟪w, μ⟫) := by
          ext ξ; rw [inner_sub_right]; ring
        rw [hpt_std]
        exact (((innerSL ℝ w).comp_memLp' hQM2.2).sub (memLp_const _)).const_mul (-s⁻¹)
      have hfn : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ -⟪w, ξ⟫) =
          fun ξ ↦ s * (-⟪w, ξ - μ⟫ / s) + (-⟪μ, w⟫) := by
        ext ξ; rw [inner_sub_right, real_inner_comm μ w]; field_simp [hs.ne']; ring
      rw [hfn, (hR Q hQS).1 _ (hlp_std.const_mul s) (-⟪μ, w⟫),
        (hR Q hQS).2 _ hlp_std s hs.le]
      ring
    let T := (fun Q ↦ R Q (fun ξ ↦ -⟪w, ξ - μ⟫ / s)) '' structuredChebyshevSet S μ S₀
    have hTeq : T = intrinsicStandardRiskSet S R :=
      image_structuredChebyshevSet_eq_intrinsicStandardRiskSet hS hQ₀ hLaw μ hS₀ hpos
    have hTne : T.Nonempty := ⟨_, mem_image_of_mem _ hQ_wit⟩
    have hTbdd : BddAbove T := hTeq ▸ hbdd
    have himg : ((fun Q ↦ R Q (fun ξ ↦ -⟪w, ξ⟫)) '' structuredChebyshevSet S μ S₀) =
        (fun x ↦ -⟪μ, w⟫ + s * x) '' T := by
      ext y; simp only [mem_image, T]
      exact ⟨fun ⟨Q, hQ, hy⟩ ↦ ⟨_, ⟨Q, hQ, rfl⟩, hy ▸ (hpt Q hQ).symm⟩,
        fun ⟨_, ⟨Q, hQ, rfl⟩, hy⟩ ↦ ⟨Q, hQ, hy ▸ hpt Q hQ⟩⟩
    rw [himg, intrinsicStandardRiskCoeff_def, ← hTeq]
    refine le_antisymm (csSup_le (hTne.image _) ?_) ?_
    · rintro _ ⟨x, hx, rfl⟩; nlinarith [le_csSup hTbdd hx]
    · have h_ub : BddAbove ((fun x ↦ -⟪μ, w⟫ + s * x) '' T) := by
        rcases hTbdd with ⟨M, hM⟩
        exact ⟨-⟪μ, w⟫ + s * M, by rintro _ ⟨x, hx, rfl⟩; nlinarith [hM hx]⟩
      suffices hle : sSup T ≤ (sSup ((fun x ↦ -⟪μ, w⟫ + s * x) '' T) + ⟪μ, w⟫) / s by
        have hmul := mul_le_mul_of_nonneg_left hle hs.le
        have hcan : s * ((sSup ((fun x ↦ -⟪μ, w⟫ + s * x) '' T) + ⟪μ, w⟫) / s) =
            sSup ((fun x ↦ -⟪μ, w⟫ + s * x) '' T) + ⟪μ, w⟫ := by field_simp [hs.ne']
        linarith
      refine csSup_le hTne fun x hx ↦ (le_div_iff₀ hs).mpr ?_
      linarith [le_csSup h_ub (mem_image_of_mem (fun x ↦ -⟪μ, w⟫ + s * x) hx)]

/-- Every symmetric distribution in `M2 n` is symmetric around its expectation `∫ x, x ∂Q`. -/
lemma symmetricDist_map_sub_mean_eq {Q : Measure (EuclideanSpace ℝ (Fin n))}
    (hQ : IsSymmetricDist Q) :
    Q.map (fun x ↦ x - ∫ y, y ∂Q) = Q.map (fun x ↦ (∫ y, y ∂Q) - x) := by
  rcases hQ with ⟨hQM2, μ₀, hsym⟩
  have _ : IsProbabilityMeasure Q := hQM2.1
  have hmean : ∫ x, x ∂Q = μ₀ := by
    have hL : ∫ z, z ∂(Q.map (fun x ↦ x - μ₀)) = (∫ x, x ∂Q) - μ₀ := by
      have h := integral_id_map_affine_of_mem_M2 hQM2 1 (-μ₀)
      simpa only [Matrix.toLpLin_one, LinearMap.id_apply, sub_eq_add_neg] using h
    have hR : ∫ z, z ∂(Q.map (fun x ↦ μ₀ - x)) = μ₀ - ∫ x, x ∂Q := by
      have h := integral_id_map_affine_of_mem_M2 hQM2 (-1) μ₀
      have hfn : (fun x : EuclideanSpace ℝ (Fin n) ↦
          (-1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x + μ₀) = fun x ↦ μ₀ - x := by
        ext x i; simp [sub_eq_add_neg, add_comm]
      have hlin : (-1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin (∫ x, x ∂Q) = -∫ x, x ∂Q := by
        ext i; simp
      rw [hfn, hlin] at h
      simpa only [sub_eq_add_neg, add_comm] using h
    rw [hsym, hR] at hL
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) hL
    simp only [PiLp.sub_apply] at hi; linarith
  rwa [hmean]

private lemma standardRiskCoeff_nonneg_of_coherent_of_mem
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hS_M2 : S ⊆ M2 n)
    {R : Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hLaw : IsLawInvariantFamily (M2 n) R)
    (hCoh : ∀ Q ∈ S, IsCoherentRisk Q (R Q))
    {μ : EuclideanSpace ℝ (Fin n)} {S₀ : Matrix (Fin n) (Fin n) ℝ}
    {Q : Measure (EuclideanSpace ℝ (Fin n))}
    (hQmem : Q ∈ structuredChebyshevSet S μ S₀) (hQsym : IsSymmetricDist Q)
    (w : EuclideanSpace ℝ (Fin n))
    (hbdd : BddAbove ((fun Q ↦ R Q (fun ξ ↦ -⟪w, ξ - μ⟫ / Real.sqrt ⟪w, S₀.toEuclideanLin w⟫)) ''
      structuredChebyshevSet S μ S₀)) :
    0 ≤ standardRiskCoeff S R μ S₀ w := by
  have hQS : Q ∈ S := hQmem.1
  have hQM2 : Q ∈ M2 n := hS_M2 hQS
  have _ : IsProbabilityMeasure Q := hQM2.1
  have hQm : ∫ x, x ∂Q = μ := hQmem.2.1
  set s := Real.sqrt ⟪w, S₀.toEuclideanLin w⟫
  let f : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦ ⟪w, ξ - μ⟫ / s
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦ -⟪w, ξ - μ⟫ / s
  have hf_meas : Measurable f := (by fun_prop : Continuous f).measurable
  have hg_meas : Measurable g := (by fun_prop : Continuous g).measurable
  have hsym_μ : Q.map (fun x ↦ x - μ) = Q.map (fun x ↦ μ - x) := by
    have h := symmetricDist_map_sub_mean_eq hQsym; rwa [hQm] at h
  have hmap_fg : Q.map f = Q.map g := by
    have hdiv_meas : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪w, z⟫ / s) :=
      (by fun_prop : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪w, z⟫ / s)).measurable
    have hsub1 : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ x - μ) :=
      (by fun_prop : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ x - μ)).measurable
    have hsub2 : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ μ - x) :=
      (by fun_prop : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ μ - x)).measurable
    have hf_eq : Q.map f = (Q.map (fun x ↦ x - μ)).map (fun z ↦ ⟪w, z⟫ / s) :=
      (Measure.map_map hdiv_meas hsub1).symm
    have hg_eq : Q.map g = (Q.map (fun x ↦ μ - x)).map (fun z ↦ ⟪w, z⟫ / s) := by
      rw [Measure.map_map hdiv_meas hsub2]
      congr 1; ext ξ; simp only [g, Function.comp_apply]
      rw [show μ - ξ = -(ξ - μ) by abel, inner_neg_right]
    rw [hf_eq, hsym_μ, hg_eq]
  have hfg_risk : R Q f = R Q g := hLaw Q hQM2 Q hQM2 f g hf_meas hg_meas hmap_fg
  have hlp_base : MemLp (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ⟪w, ξ⟫ - ⟪w, μ⟫) 2 Q :=
    ((innerSL ℝ w).comp_memLp' hQM2.2).sub (memLp_const _)
  have hf_lp : MemLp f 2 Q := by
    have hpt : f = fun ξ ↦ s⁻¹ * (⟪w, ξ⟫ - ⟪w, μ⟫) := by
      ext ξ; dsimp [f]; rw [inner_sub_right]; ring
    rw [hpt]
    exact hlp_base.const_mul s⁻¹
  have hg_lp : MemLp g 2 Q := by
    have hpt : g = fun ξ ↦ (-s⁻¹) * (⟪w, ξ⟫ - ⟪w, μ⟫) := by
      ext ξ; dsimp [g]; rw [inner_sub_right]; ring
    rw [hpt]
    exact hlp_base.const_mul (-s⁻¹)
  obtain ⟨_, hpos_hom, _, hconv⟩ := hCoh Q hQS
  have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) * R Q f + (1 / 2 : ℝ) * R Q g := by
    have hcvx := hconv f g hf_lp hg_lp (1 / 2) ⟨by norm_num, by norm_num⟩
    have hzero_fn : (fun x ↦ (1 / 2 : ℝ) * f x + (1 - 1 / 2) * g x) = fun _ ↦ (0 : ℝ) := by
      ext x; dsimp [f, g]; ring
    rw [hzero_fn, hpos_hom.map_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at hcvx
    exact hcvx
  have hg_nn : 0 ≤ R Q g := by linarith
  exact hg_nn.trans (le_csSup hbdd ⟨Q, hQmem, rfl⟩)

/-- **Proposition 5 (`prop:alpha:positive`) — Non-negativity of `standardRiskCoeff`**:
if `R` is a law-invariant family of coherent risk measures on `M2 n` and `S` is a structural
ambiguity set containing a symmetric distribution with positive definite covariance matrix, then
`0 ≤ standardRiskCoeff S R μ S₀ w`. -/
theorem standardRiskCoeff_nonneg_of_coherent
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hS : IsStructuralAmbiguitySet S)
    {R : Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hLaw : IsLawInvariantFamily (M2 n) R)
    (hCoh : ∀ Q ∈ S, IsCoherentRisk Q (R Q))
    (hQsym : ∃ Q₀ ∈ S, IsSymmetricDist Q₀ ∧ (TauCeti.covMatrix Q₀).PosDef)
    (μ : EuclideanSpace ℝ (Fin n)) {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef)
    (w : EuclideanSpace ℝ (Fin n)) :
    0 ≤ standardRiskCoeff S R μ S₀ w := by
  by_cases hbdd : BddAbove
      ((fun Q ↦ R Q (fun ξ ↦ -⟪w, ξ - μ⟫ / Real.sqrt ⟪w, S₀.toEuclideanLin w⟫)) ''
        structuredChebyshevSet S μ S₀)
  · rcases hQsym with ⟨Q₀, hQ₀S, hsym₀, hC₀_pd⟩
    have hQ₀M2 : Q₀ ∈ M2 n := hS.subset_M2 hQ₀S
    let A : Matrix (Fin n) (Fin n) ℝ := optimalTransportMatrix (TauCeti.covMatrix Q₀) S₀
    let b : EuclideanSpace ℝ (Fin n) := μ - A.toEuclideanLin (∫ x, x ∂Q₀)
    have hA : A.PosSemidef := posSemidef_optimalTransportMatrix hC₀_pd S₀
    let Q : Measure (EuclideanSpace ℝ (Fin n)) := Q₀.map (fun x ↦ A.toEuclideanLin x + b)
    have hQS : Q ∈ S := hS.map_affine_of_posSemidef hQ₀S hA b
    have hQm : ∫ x, x ∂Q = μ := by
      rw [integral_id_map_affine_of_mem_M2 hQ₀M2 A b]
      dsimp only [b]; abel
    have hQc : TauCeti.covMatrix Q = S₀ := by
      rw [covMatrix_map_affine_of_mem_M2 hQ₀M2 A b]
      exact optimalTransportMatrix_mul_eq hC₀_pd hS₀
    have hQmem : Q ∈ structuredChebyshevSet S μ S₀ := ⟨hQS, hQm, hQc⟩
    have hQsym' : IsSymmetricDist Q :=
      (isStructuralAmbiguitySet_symmetricDist n).map_affine_of_posSemidef hsym₀ hA b
    exact standardRiskCoeff_nonneg_of_coherent_of_mem hS.subset_M2 hLaw hCoh hQmem hQsym' w hbdd
  · rw [standardRiskCoeff_def, Real.sSup_of_not_bddAbove hbdd]

/-- **Proposition 5 (`prop:alpha:positive`) — Non-negativity of `standardRiskCoeff` for stable
ambiguity sets**: if `R` is a law-invariant family of coherent risk measures on `M2 n` and `S` is
a stable structural ambiguity set containing a symmetric distribution with non-zero covariance
matrix, then `0 ≤ standardRiskCoeff S R μ S₀ w`. -/
theorem standardRiskCoeff_nonneg_of_coherent_of_stable
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hS : IsStableAmbiguitySet S)
    {R : Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hLaw : IsLawInvariantFamily (M2 n) R)
    (hCoh : ∀ Q ∈ S, IsCoherentRisk Q (R Q))
    (hQsym : ∃ Q₀ ∈ S, IsSymmetricDist Q₀ ∧ TauCeti.covMatrix Q₀ ≠ 0)
    (μ : EuclideanSpace ℝ (Fin n)) {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef)
    (w : EuclideanSpace ℝ (Fin n)) :
    0 ≤ standardRiskCoeff S R μ S₀ w := by
  by_cases hbdd : BddAbove
      ((fun Q ↦ R Q (fun ξ ↦ -⟪w, ξ - μ⟫ / Real.sqrt ⟪w, S₀.toEuclideanLin w⟫)) ''
        structuredChebyshevSet S μ S₀)
  · rcases hQsym with ⟨Q₀, hQ₀S, hsym₀, hcov_ne⟩
    obtain ⟨Q, hQ⟩ := nonempty_structuredChebyshevSet_of_stable
      (hS.inter (isStableAmbiguitySet_symmetricDist n)) ⟨Q₀, ⟨hQ₀S, hsym₀⟩, hcov_ne⟩ μ hS₀
    exact standardRiskCoeff_nonneg_of_coherent_of_mem hS.subset_M2 hLaw hCoh
      ⟨hQ.1.1, hQ.2.1, hQ.2.2⟩ hQ.1.2 w hbdd
  · rw [standardRiskCoeff_def, Real.sSup_of_not_bddAbove hbdd]

/-- **Proposition 5 (`prop:alpha:positive`) — Non-negativity of `intrinsicStandardRiskCoeff`**:
if `R` is a law-invariant family of coherent risk measures on `M2 n` and `S ⊆ M2 n` is closed
under PSD affine pushforwards (`IsStructuralAmbiguitySet S`) and contains a symmetric distribution
with non-zero covariance, then `0 ≤ intrinsicStandardRiskCoeff S R`. -/
theorem intrinsicStandardRiskCoeff_nonneg_of_coherent
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hS : IsStructuralAmbiguitySet S)
    {R : Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ}
    (hLaw : IsLawInvariantFamily (M2 n) R)
    (hCoh : ∀ Q ∈ S, IsCoherentRisk Q (R Q))
    (hQsym : ∃ Q₀ ∈ S, IsSymmetricDist Q₀ ∧ TauCeti.covMatrix Q₀ ≠ 0) :
    0 ≤ intrinsicStandardRiskCoeff S R := by
  by_cases hbdd : BddAbove (intrinsicStandardRiskSet S R)
  · rcases hQsym with ⟨Q₀, hQ₀S, hsym₀, hcov_ne⟩
    have hQ₀M2 : Q₀ ∈ M2 n := hS.subset_M2 hQ₀S
    let C₀ := TauCeti.covMatrix Q₀
    have hC₀ : C₀.PosSemidef := posSemidef_covMatrix_of_mem_M2 hQ₀M2
    have hex_pos : ∃ u : EuclideanSpace ℝ (Fin n), 0 < ⟪u, C₀.toEuclideanLin u⟫ := by
      by_contra! hall
      have hzero_quad : ∀ u : EuclideanSpace ℝ (Fin n), ⟪u, C₀.toEuclideanLin u⟫ = 0 := fun u ↦
        le_antisymm (hall u) (inner_posSemidef_nonneg_of_psd hC₀ u)
      apply hcov_ne; ext i j
      have hij_sym : C₀ j i = C₀ i j := (congrFun (congrFun hC₀.isHermitian.eq j) i).symm
      let e_i : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single i (1 : ℝ))
      let e_j : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single j (1 : ℝ))
      have hii : C₀ i i = 0 := by
        simpa [e_i, PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using
          hzero_quad e_i
      have hjj : C₀ j j = 0 := by
        simpa [e_j, PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using
          hzero_quad e_j
      by_cases h_eq : i = j
      · subst h_eq; exact hii
      · have hsum := hzero_quad (e_i + e_j)
        simp only [e_i, e_j, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.add_apply,
          Pi.single_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_add, mul_ite,
          mul_one, mul_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte] at hsum
        rw [hii, hjj, hij_sym] at hsum; change C₀ i j = 0; linarith
    rcases hex_pos with ⟨u₀, hu₀⟩
    let s₀ := Real.sqrt ⟪u₀, C₀.toEuclideanLin u₀⟫
    have hs₀ : 0 < s₀ := Real.sqrt_pos.mpr hu₀
    let v : EuclideanSpace ℝ (Fin n) := (1 / s₀) • u₀
    let Q := Q₀.map (fun x ↦ (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x + (-∫ y, y ∂Q₀))
    have hQS : Q ∈ S := hS.map_affine_of_posSemidef hQ₀S Matrix.PosSemidef.one (-∫ y, y ∂Q₀)
    have hQM2 : Q ∈ M2 n := hS.subset_M2 hQS
    have _ : IsProbabilityMeasure Q := hQM2.1
    have hQm : ∫ x, x ∂Q = 0 := by
      rw [integral_id_map_affine_of_mem_M2 hQ₀M2 1 (-∫ y, y ∂Q₀), Matrix.toLpLin_one,
        LinearMap.id_apply, add_neg_cancel]
    have hQc : TauCeti.covMatrix Q = C₀ := by
      rw [covMatrix_map_affine_of_mem_M2 hQ₀M2 1 (-∫ y, y ∂Q₀), Matrix.transpose_one,
        Matrix.one_mul, Matrix.mul_one]
    have hv_m : ∫ x, ⟪v, x⟫ ∂Q = 0 := by
      rw [integral_inner_eq_of_mem_M2 hQM2 v, hQm, inner_zero_right]
    have hv_sq : ∫ x, ⟪v, x⟫ ^ 2 ∂Q = 1 := by
      have hsub : (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪v, x⟫ ^ 2) =
          fun x ↦ ⟪v, x - ∫ y, y ∂Q⟫ ^ 2 := by rw [hQm]; ext x; simp
      rw [hsub, integral_inner_sub_sq_eq_of_mem_M2 hQM2 v, hQc]
      simp only [v, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
      have hsq : s₀ ^ 2 = ⟪u₀, C₀.toEuclideanLin u₀⟫ := Real.sq_sqrt hu₀.le
      field_simp [hs₀.ne']; linarith
    have hQ_sym : Q.map (fun x ↦ x) = Q.map (fun x ↦ -x) := by
      have hsym_Q : IsSymmetricDist Q :=
        (isStructuralAmbiguitySet_symmetricDist n).map_affine_of_posSemidef hsym₀
          Matrix.PosSemidef.one (-∫ y, y ∂Q₀)
      have h := symmetricDist_map_sub_mean_eq hsym_Q
      rw [hQm] at h
      simpa only [sub_zero, zero_sub] using h
    have hmap_neg : Q.map (fun x ↦ ⟪v, x⟫) = Q.map (fun x ↦ -⟪v, x⟫) := by
      have hneg_meas : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ -x) :=
        (by fun_prop : Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ -x)).measurable
      have hv_meas : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪v, z⟫) :=
        (by fun_prop : Continuous (fun z : EuclideanSpace ℝ (Fin n) ↦ ⟪v, z⟫)).measurable
      have hR : Q.map (fun x ↦ -⟪v, x⟫) = (Q.map (fun x ↦ -x)).map (fun z ↦ ⟪v, z⟫) := by
        rw [Measure.map_map hv_meas hneg_meas]
        exact congrArg (fun g ↦ Q.map g) (funext fun x ↦ (inner_neg_right v x).symm)
      have hL : (Q.map (fun x ↦ x)).map (fun z ↦ ⟪v, z⟫) = Q.map (fun x ↦ ⟪v, x⟫) := by
        have hid : Q.map (fun x : EuclideanSpace ℝ (Fin n) ↦ x) = Q := Measure.map_id
        rw [hid]
      rw [← hL, hQ_sym, hR]
    have heq_risk : R Q (fun x ↦ ⟪v, x⟫) = R Q (fun x ↦ -⟪v, x⟫) :=
      hLaw Q hQM2 Q hQM2 _ _ (by fun_prop) (by fun_prop) hmap_neg
    obtain ⟨_, hpos_hom, _, hconv⟩ := hCoh Q hQS
    have hv_lp : MemLp (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪v, x⟫) 2 Q :=
      (innerSL ℝ v).comp_memLp' hQM2.2
    have hcvx := hconv (fun x ↦ ⟪v, x⟫) (fun x ↦ -⟪v, x⟫) hv_lp hv_lp.neg (1 / 2)
      ⟨by norm_num, by norm_num⟩
    have hzero_fn : (fun x ↦ (1 / 2 : ℝ) * ⟪v, x⟫ + (1 - 1 / 2) * (-⟪v, x⟫)) =
        fun _ ↦ (0 : ℝ) := by ext x; ring
    rw [hzero_fn, hpos_hom.map_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← heq_risk] at hcvx
    have hnn : 0 ≤ R Q (fun x ↦ ⟪v, x⟫) := by linarith
    exact hnn.trans (le_csSup hbdd ⟨Q, v, hQS, hv_m, hv_sq, rfl⟩)
  · rw [intrinsicStandardRiskCoeff_def, Real.sSup_of_not_bddAbove hbdd]

end StandardRiskCoeffIndep

end Papers.arxiv_2112_09959

end
