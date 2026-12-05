module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Soize, "Stochastic elliptic
   operators defined by non-gaussian random fields with uncertain spectrum", arXiv:2106.07706,
   https://arxiv.org/abs/2106.07706. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_07706.EffectiveElasticityContinuity
public import Papers.arxiv_2106_07706.SeparableSpectrumExample
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.StrongLaw
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Probability.Cdf

/-!
# Second-Order Eigenvalue Bounds, Monte Carlo Solver, and Section 6 Illustration

This module completes the formalization of Christian Soize, *Stochastic elliptic operators defined
by non-gaussian random fields with uncertain spectrum* (`arXiv:2106.07706v1`), proved under
standard Lean axioms:

* **Corollary 2**: uniform deterministic Frobenius
  bound `∑ k, λ_k(S, ξ)² ≤ 168 c̲_ε⁻² γ_ℂ(ξ)⁴ + 2 γ_ℂ(ξ)²`, Rayleigh lower bound
  `c̲_ε ≤ λ_k(S, ξ)`, `L²(P)` second-order integrability of `Λ̃` and `[ℂ̃^{eff}]`, finite
  second-moment identity `E{‖Λ̃‖₂²} = γ_λ² ≤ 168 c̲_ε⁻² E{Γ_ℂ⁴} + 2 E{Γ_ℂ²}`, and strict
  positivity `0 < c̲_ε ≤ E{Λ̃₁}`.
* **Section 5.6**: Monte Carlo eigenvalue convergence function `conv(κ_sim)`,
  positivity, finite-sample square-expectation unbiasedness, and almost-sure strong-law convergence
  to `‖[C̲]‖_F⁻¹ γ_λ` as `κ_sim → ∞`.
* **Section 6**: unit cube domain `Ω = (0, 1)³` with `|Ω| = 1`, orthotropic
  mean compliance/elasticity matrices for any positive shear moduli `(G₂₃, G₃₁, G₁₂)` (`∈ 𝕄₆⁺`),
  uniform correlation-length distributions (`E{W_j} = L_c`, `Var(W_j) = (L_c δ_{L_c})²`),
  normalized largest eigenvalue `Λ₁ = Λ̃₁ / E{Λ̃₁}`, CDF difference identity
  `P(η) = F_{Λ₁}(1 + η) - F_{Λ₁}(1 - η)`, monotonicity, and a joint intended-domain witness
  inhabiting Proposition 4, Corollary 1, Definition 8, Proposition 5, Corollary 2, Section 5.6, and
  Section 6 simultaneously.

## Source correspondence

* `manuscriptArXiv.tex` (`arXiv:2106.07706v1`, lines 1150–1250):
  `\label{corollary:2}`, Section 5.6, and Section 6.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for statement notes in earlier
modules and `Papers/arxiv_2106_07706/README.md` for Section 6 shear-modulus parameterization.
-/

public section

noncomputable section

namespace Papers.arxiv_2106_07706

open Bornology Filter MeasureTheory ProbabilityTheory Real Set TopologicalSpace Topology
open scoped Distributions ENNReal Gradient InnerProductSpace Matrix NNReal

/-! ### 1. Corollary 2: Second-Order Properties of `[ℂ̃^{eff}]` and `Λ̃` (`Eq. (71)`) -/

private lemma volume_pos_of_isOpen_nonempty (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (hΩ_ne : (Ω : Set Space3).Nonempty) :
    0 < (volume (Ω : Set Space3)).toReal :=
  ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hΩ_ne).ne' hΩ.measure_lt_top.ne

/-- Lower eigenvalue bound `c̲_ε ≤ λ_k(S, ξ)` for every ordered eigenvalue `k ∈ Fin 6` and
every bounded nonempty open domain `Ω ⊆ ℝ³`. -/
theorem detEffectiveEigenvalues_ge_coercivityConst {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (hΩ_ne : (Ω : Set Space3).Nonempty)
    (C₀ : PosDefMatrix6) {c₀ ε δc : ℝ} (hc₀ : 0 < c₀)
    (hC₀ : ∀ ω : VoigtVec,
      c₀ * ‖ω‖ ^ 2 ≤ ⟪((C₀.1 : Matrix (Fin 6) (Fin 6) ℝ)).toEuclideanLin ω, ω⟫_ℝ)
    (hε : 0 < ε) (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (ξ : XiCoord νh) (k : Fin 6) :
    coercivityConst c₀ ε ≤
      detEffectiveEigenvalues Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q S ξ k := by
  have hpd := detEffectiveMatrix_posDef Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q S ξ
  let hS : (detEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ).IsHermitian := hpd.isHermitian
  let e : Fin (Fintype.card (Fin 6)) ≃ Fin 6 :=
    Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin 6)))
  let k' : Fin (Fintype.card (Fin 6)) := Fin.cast (Fintype.card_fin 6).symm k
  let v : VoigtVec := hS.eigenvectorBasis (e k')
  have hv_norm : ‖v‖ = 1 := hS.eigenvectorBasis.orthonormal.norm_eq_one (e k')
  have hAv : (detEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ).toEuclideanLin v =
      (hS.eigenvalues₀ k') • v := by
    dsimp only [v]
    rw [Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis hS (e k'),
      Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hS k', RCLike.ofReal_real_eq_id, id_eq]
  have hcoer := detEffectiveMatrix_rayleigh_coercive Ω hΩ hΩ_ne C₀ hc₀ hC₀ hε hδ₀ hδ₁ χ q S ξ v
  rw [hAv, real_inner_smul_left, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one,
    mul_one] at hcoer
  rw [detEffectiveEigenvalues_def]
  exact hcoer

private lemma sum_smul_single_apply (g : Fin 6 → ℝ) (k : Fin 6) :
    (∑ a : Fin 6, g a • EuclideanSpace.single a (1 : ℝ)) k = g k := by
  rw [WithLp.ofLp_sum]
  simp [Pi.single_apply]

private lemma frobeniusNorm_voigt_vec_eq_sum_sq (g : Fin 6 → ℝ) :
    ‖∑ a : Fin 6, g a • EuclideanSpace.single a (1 : ℝ)‖ ^ 2 = ∑ a : Fin 6, g a ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sum_smul_single_apply, Real.norm_eq_abs, sq_abs]

private lemma sum_elasticityTensor_mul_symm_eq (M : Matrix (Fin 6) (Fin 6) ℝ)
    {E : Matrix (Fin 3) (Fin 3) ℝ} (hE : E.IsSymm) (a : Fin 6) :
    ∑ p : Fin 3, ∑ q' : Fin 3,
        elasticityTensorOfMatrix M (voigtEquiv.symm a).1.1 (voigtEquiv.symm a).1.2 p q' *
          E p q' =
      (M.toEuclideanLin (strainVoigtVec E)) a := by
  have hrc := voigt_row_contraction_general M (voigtEquiv.symm a).1.1 (voigtEquiv.symm a).1.2 hE
  have ha_pair : voigtPair (voigtEquiv.symm a).1.1 (voigtEquiv.symm a).1.2 = a := by
    rw [voigtPair_of_le (voigtEquiv.symm a).2]
    exact voigtEquiv.apply_symm_apply a
  rw [ha_pair, EuclideanSpace.inner_single_right, one_mul, starRingEnd_apply, star_trivial] at hrc
  exact hrc

private lemma frobeniusNorm_matrix_of_eq (M : Fin 3 → Fin 3 → ℝ) :
    frobeniusNorm (Matrix.of M) = √(∑ p : Fin 3, ∑ q' : Fin 3, M p q' ^ 2) := by
  rw [frobeniusNorm_def, frobeniusInner_apply]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q' _ ↦ ?_
  rw [Matrix.of_apply, sq]

private lemma frobeniusNorm_matrix_of_sq (M : Fin 3 → Fin 3 → ℝ) :
    frobeniusNorm (Matrix.of M) ^ 2 = ∑ p : Fin 3, ∑ q' : Fin 3, M p q' ^ 2 := by
  rw [frobeniusNorm_sq]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q' _ ↦ ?_
  rw [Matrix.of_apply]

private lemma norm_matrix_toEuclideanLin_strainVoigt_le (M : Matrix (Fin 6) (Fin 6) ℝ)
    {γ : ℝ} (hγ_nn : 0 ≤ γ) (hM : frobeniusNorm M ≤ γ)
    {E : Matrix (Fin 3) (Fin 3) ℝ} (hE : E.IsSymm) :
    ‖M.toEuclideanLin (strainVoigtVec E)‖ ≤ √2 * γ * frobeniusNorm E := by
  have h1 : ‖M.toEuclideanLin (strainVoigtVec E)‖ ≤ matrixOpNorm M * ‖strainVoigtVec E‖ := by
    rw [matrixOpNorm_def]
    exact ContinuousLinearMap.le_opNorm M.toEuclideanLin.toContinuousLinearMap (strainVoigtVec E)
  have h2 : matrixOpNorm M ≤ γ := (matrixOpNorm_le_frobeniusNorm M).trans hM
  have h3 : ‖strainVoigtVec E‖ ≤ √2 * frobeniusNorm E := by
    refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg 2) (frobeniusNorm_nonneg E))
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    exact norm_strainVoigtVec_sq_le_two_mul_frobeniusNorm_sq hE
  calc ‖M.toEuclideanLin (strainVoigtVec E)‖
      ≤ matrixOpNorm M * ‖strainVoigtVec E‖ := h1
    _ ≤ γ * (√2 * frobeniusNorm E) := mul_le_mul h2 h3 (norm_nonneg _) hγ_nn
    _ = √2 * γ * frobeniusNorm E := by ring

private lemma sum_voigt_integral_sq_eq_norm_sq {μ : Measure Space3} {V : Space3 → VoigtVec}
    (hf_int : ∀ a : Fin 6, Integrable (fun x ↦ V x a) μ) :
    ∑ a : Fin 6, (-∫ x, V x a ∂μ) ^ 2 = ‖∫ x, V x ∂μ‖ ^ 2 := by
  have hV_sum : V = fun x ↦ ∑ a : Fin 6, V x a • EuclideanSpace.single a (1 : ℝ) := by
    funext x
    exact PiLp.ext fun k ↦ (sum_smul_single_apply (fun a ↦ V x a) k).symm
  have hint_eq : ∫ x, V x ∂μ =
      ∑ a : Fin 6, (∫ x, V x a ∂μ) • EuclideanSpace.single a (1 : ℝ) := by
    conv_lhs => rw [hV_sum, integral_finsetSum Finset.univ fun a _ ↦ (hf_int a).smul_const _]
    exact Finset.sum_congr rfl fun a _ ↦ integral_smul_const (fun x ↦ V x a) _
  rw [hint_eq, frobeniusNorm_voigt_vec_eq_sum_sq]
  exact Finset.sum_congr rfl fun a _ ↦ neg_sq _

private lemma integral_frobeniusNorm_strain_le (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (u : TauCeti.PDE.SobolevH10Vec Ω) :
    MemLp (fun x ↦ frobeniusNorm (Matrix.of fun p q' ↦
      TauCeti.PDE.sobolevSymmStrainL (TauCeti.PDE.sobolevH10VecInclL u) p q' x))
      2 (volume.restrict (Ω : Set Space3)) ∧
    ∫ x in (Ω : Set Space3), frobeniusNorm (Matrix.of fun p q' ↦
      TauCeti.PDE.sobolevSymmStrainL (TauCeti.PDE.sobolevH10VecInclL u) p q' x) ≤
      √((volume (Ω : Set Space3)).toReal) * strainNorm Ω u := by
  let μ := volume.restrict (Ω : Set Space3)
  have hfin : IsFiniteMeasure μ := ⟨by simpa [μ] using hΩ.measure_lt_top⟩
  let E : Space3 → Matrix (Fin 3) (Fin 3) ℝ := fun x ↦
    Matrix.of fun p q' ↦
      TauCeti.PDE.sobolevSymmStrainL (TauCeti.PDE.sobolevH10VecInclL u) p q' x
  have hFE_meas : AEStronglyMeasurable (fun x ↦ frobeniusNorm (E x)) μ := by
    have hmeas : AEStronglyMeasurable (fun x ↦ √(∑ p : Fin 3, ∑ q' : Fin 3,
        (TauCeti.PDE.sobolevSymmStrainL (TauCeti.PDE.sobolevH10VecInclL u) p q' x) ^ 2)) μ :=
      Continuous.comp_aestronglyMeasurable continuous_sqrt
        (Finset.aestronglyMeasurable_fun_sum Finset.univ fun p _ ↦
          Finset.aestronglyMeasurable_fun_sum Finset.univ fun q' _ ↦
            ((Lp.memLp _).aestronglyMeasurable).pow 2)
    exact hmeas.congr (Eventually.of_forall fun x ↦ (frobeniusNorm_matrix_of_eq _).symm)
  have hFE_sq : ∫ x, frobeniusNorm (E x) ^ 2 ∂μ = strainNorm Ω u ^ 2 :=
    (strainNorm_sq_eq_integral_frobeniusNorm_sq Ω u).symm
  have hFE_int_sq : Integrable (fun x ↦ frobeniusNorm (E x) ^ 2) μ := by
    have hint : Integrable (fun x ↦ ∑ p : Fin 3, ∑ q' : Fin 3,
        (TauCeti.PDE.sobolevSymmStrainL (TauCeti.PDE.sobolevH10VecInclL u) p q' x) ^ 2) μ :=
      integrable_finsetSum Finset.univ fun p _ ↦ integrable_finsetSum Finset.univ fun q' _ ↦
        (Lp.memLp _).integrable_sq
    exact hint.congr (Eventually.of_forall fun x ↦ (frobeniusNorm_matrix_of_sq _).symm)
  have hFE_lp : MemLp (fun x ↦ frobeniusNorm (E x)) 2 μ :=
    (memLp_two_iff_integrable_sq hFE_meas).mpr hFE_int_sq
  refine ⟨hFE_lp, ?_⟩
  let oneLp : Lp ℝ 2 μ := Lp.const 2 μ (1 : ℝ)
  let FE : Lp ℝ 2 μ := hFE_lp.toLp _
  have hinner : ∫ x, frobeniusNorm (E x) ∂μ = ⟪oneLp, FE⟫_ℝ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ), hFE_lp.coeFn_toLp] with x h1 h2
    rw [h1, h2, Function.const_apply, RCLike.inner_apply, conj_trivial, mul_one]
  have h1norm : ‖oneLp‖ = √((volume (Ω : Set Space3)).toReal) := by
    rw [← Real.sqrt_sq (norm_nonneg oneLp), ← Lp.integral_norm_sq_eq_norm_sq oneLp]
    congr 1
    have hae : (fun x ↦ ‖oneLp x‖ ^ 2) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ)] with x hx
      rw [hx, Function.const_apply, norm_one, one_pow]
    rw [integral_congr_ae hae, integral_const, Measure.real_def, Measure.restrict_apply_univ,
      smul_eq_mul, mul_one]
  have hFEnorm : ‖FE‖ = strainNorm Ω u := by
    have hsq : ‖FE‖ ^ 2 = strainNorm Ω u ^ 2 := by
      rw [← Lp.integral_norm_sq_eq_norm_sq FE, ← hFE_sq]; refine integral_congr_ae ?_
      filter_upwards [hFE_lp.coeFn_toLp] with x hx; rw [hx, Real.norm_eq_abs, sq_abs]
    exact le_antisymm (le_of_sq_le_sq hsq.le (strainNorm_nonneg Ω u))
      (le_of_sq_le_sq hsq.ge (norm_nonneg FE))
  rw [hinner, ← h1norm, ← hFEnorm]; exact real_inner_le_norm oneLp FE

private lemma row_sum_voigt_integral_sq_le (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3))
    {c : Space3 → Matrix (Fin 6) (Fin 6) ℝ} {γ K : ℝ} (hγ_nn : 0 ≤ γ)
    (hγ : ∀ x, frobeniusNorm (c x) ≤ γ)
    (E : Space3 → Matrix (Fin 3) (Fin 3) ℝ) (hE_symm : ∀ x, (E x).IsSymm)
    (hsum_int : ∀ a : Fin 6, Integrable (fun x ↦ ∑ p : Fin 3, ∑ q' : Fin 3,
      elasticityTensorOfMatrix (c x) (voigtEquiv.symm a).1.1 (voigtEquiv.symm a).1.2 p q' *
        E x p q') (volume.restrict (Ω : Set Space3)))
    (hFE_lp : MemLp (fun x ↦ frobeniusNorm (E x)) 2 (volume.restrict (Ω : Set Space3)))
    (hFE_cs : ∫ x in (Ω : Set Space3), frobeniusNorm (E x) ≤
      √((volume (Ω : Set Space3)).toReal) * K) :
    ∑ a : Fin 6, (-∫ x in (Ω : Set Space3), ∑ p : Fin 3, ∑ q' : Fin 3,
        elasticityTensorOfMatrix (c x) (voigtEquiv.symm a).1.1 (voigtEquiv.symm a).1.2 p q' *
          E x p q') ^ 2 ≤
      2 * (volume (Ω : Set Space3)).toReal * γ ^ 2 * K ^ 2 := by
  let μ := volume.restrict (Ω : Set Space3)
  have hfin : IsFiniteMeasure μ := ⟨by simpa [μ] using hΩ.measure_lt_top⟩
  let V : Space3 → VoigtVec := fun x ↦ (c x).toEuclideanLin (strainVoigtVec (E x))
  have hrc_eq : ∀ a : Fin 6, ∀ x : Space3,
      ∑ p : Fin 3, ∑ q' : Fin 3,
        elasticityTensorOfMatrix (c x) (voigtEquiv.symm a).1.1 (voigtEquiv.symm a).1.2 p q' *
          E x p q' =
        V x a := fun a x ↦ sum_elasticityTensor_mul_symm_eq (c x) (hE_symm x) a
  have hf_int : ∀ a : Fin 6, Integrable (fun x ↦ V x a) μ :=
    fun a ↦ (hsum_int a).congr (Eventually.of_forall (hrc_eq a))
  have hV_int : Integrable V μ := by
    have hV_sum : V = fun x ↦ ∑ a : Fin 6, V x a • EuclideanSpace.single a (1 : ℝ) := by
      funext x; exact PiLp.ext fun k ↦ (sum_smul_single_apply (fun a ↦ V x a) k).symm
    rw [hV_sum]
    exact integrable_finsetSum Finset.univ fun a _ ↦ (hf_int a).smul_const _
  have hV_pt : ∀ x : Space3, ‖V x‖ ≤ √2 * γ * frobeniusNorm (E x) := fun x ↦
    norm_matrix_toEuclideanLin_strainVoigt_le (c x) hγ_nn (hγ x) (hE_symm x)
  have hV_norm_int : ∫ x, ‖V x‖ ∂μ ≤ √2 * γ * √((volume (Ω : Set Space3)).toReal) * K := by
    have hint_rhs : Integrable (fun x ↦ √2 * γ * frobeniusNorm (E x)) μ :=
      (hFE_lp.integrable one_le_two).const_mul _
    calc ∫ x, ‖V x‖ ∂μ
        ≤ ∫ x, √2 * γ * frobeniusNorm (E x) ∂μ := integral_mono hV_int.norm hint_rhs hV_pt
      _ = √2 * γ * ∫ x, frobeniusNorm (E x) ∂μ := integral_const_mul _ _
      _ ≤ √2 * γ * (√((volume (Ω : Set Space3)).toReal) * K) :=
          mul_le_mul_of_nonneg_left hFE_cs (by positivity)
      _ = √2 * γ * √((volume (Ω : Set Space3)).toReal) * K := by ring
  have hnorm_le : ‖∫ x, V x ∂μ‖ ≤ √2 * γ * √((volume (Ω : Set Space3)).toReal) * K :=
    (norm_integral_le_integral_norm V).trans hV_norm_int
  have hsum_eq : ∑ a : Fin 6, (-∫ x in (Ω : Set Space3), ∑ p : Fin 3, ∑ q' : Fin 3,
      elasticityTensorOfMatrix (c x) (voigtEquiv.symm a).1.1 (voigtEquiv.symm a).1.2 p q' *
        E x p q') ^ 2 =
      ‖∫ x, V x ∂μ‖ ^ 2 := by
    rw [← sum_voigt_integral_sq_eq_norm_sq hf_int]
    refine Finset.sum_congr rfl fun a _ ↦ congrArg (fun z ↦ (-z) ^ 2) ?_
    exact integral_congr_ae (Eventually.of_forall (hrc_eq a))
  calc ∑ a : Fin 6, (-∫ x in (Ω : Set Space3), ∑ p : Fin 3, ∑ q' : Fin 3,
          elasticityTensorOfMatrix (c x) (voigtEquiv.symm a).1.1 (voigtEquiv.symm a).1.2 p q' *
            E x p q') ^ 2
      = ‖∫ x, V x ∂μ‖ ^ 2 := hsum_eq
    _ ≤ (√2 * γ * √((volume (Ω : Set Space3)).toReal) * K) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ = 2 * (volume (Ω : Set Space3)).toReal * γ ^ 2 * K ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two,
          Real.sq_sqrt ENNReal.toReal_nonneg]
        ring

private lemma row_sum_linearForm_sq_le_of_bdd (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) {c : Space3 → Matrix (Fin 6) (Fin 6) ℝ}
    (hc_meas : AEStronglyMeasurable c (volume.restrict (Ω : Set Space3)))
    {γ : ℝ} (hγ_nn : 0 ≤ γ) (hγ : ∀ x, frobeniusNorm (c x) ≤ γ)
    (u : TauCeti.PDE.SobolevH10Vec Ω) {K : ℝ} (hu : strainNorm Ω u ≤ K) :
    ∑ a : Fin 6, (-∫ x in (Ω : Set Space3), ∑ p : Fin 3, ∑ q' : Fin 3,
        elasticityTensorOfMatrix (c x) (voigtEquiv.symm a).1.1 (voigtEquiv.symm a).1.2 p q' *
          TauCeti.PDE.sobolevSymmStrainL (TauCeti.PDE.sobolevH10VecInclL u) p q' x) ^ 2 ≤
      2 * (volume (Ω : Set Space3)).toReal * γ ^ 2 * K ^ 2 := by
  let E : Space3 → Matrix (Fin 3) (Fin 3) ℝ := fun x ↦
    Matrix.of fun p q' ↦
      TauCeti.PDE.sobolevSymmStrainL (TauCeti.PDE.sobolevH10VecInclL u) p q' x
  obtain ⟨hFE_lp, hFE_cs⟩ := integral_frobeniusNorm_strain_le Ω hΩ u
  have hsum_int : ∀ a : Fin 6, Integrable (fun x ↦ ∑ p : Fin 3, ∑ q' : Fin 3,
      elasticityTensorOfMatrix (c x) (voigtEquiv.symm a).1.1 (voigtEquiv.symm a).1.2 p q' *
        E x p q') (volume.restrict (Ω : Set Space3)) := fun a ↦
    integrable_finsetSum Finset.univ fun p _ ↦ integrable_finsetSum Finset.univ fun q' _ ↦
      integrable_elasticityTensor_mul_strain Ω hΩ hc_meas ⟨γ, fun x _ ↦ hγ x⟩
        (TauCeti.PDE.sobolevH10VecInclL u) _ _ p q'
  exact row_sum_voigt_integral_sq_le Ω hΩ hγ_nn hγ E
    (fun x ↦ strain_matrix_isSymm (TauCeti.PDE.sobolevH10VecInclL u) x) hsum_int hFE_lp
    (hFE_cs.trans (mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg _)))

private lemma row_sum_detElasticLinearForm_sq_le {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (C₀ : PosDefMatrix6) {c₀ ε δc : ℝ}
    (hc₀ : 0 < c₀)
    (hC₀ : ∀ ω : VoigtVec,
      c₀ * ‖ω‖ ^ 2 ≤ ⟪((C₀.1 : Matrix (Fin 6) (Fin 6) ℝ)).toEuclideanLin ω, ω⟫_ℝ)
    (hε : 0 < ε) (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (hAmp : 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q S.2 β' ^ 2) (ξ : XiCoord νh)
    (b : Fin 6) :
    ∑ a : Fin 6, detElasticLinearForm Ω hΩ C₀ ε δc χ q S ξ
        (voigtEquiv.symm a).1.1 (voigtEquiv.symm a).1.2
        (detHomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ
          (voigtEquiv.symm b).1.1 (voigtEquiv.symm b).1.2) ^ 2 ≤
      4 * (coercivityConst c₀ ε ^ 2)⁻¹ * (volume (Ω : Set Space3)).toReal ^ 2 *
        detGammaBoundElasticity C₀ ε δc ξ ^ 4 := by
  have hcb := elasticBilinear_continuous_and_bdd_detElasticityMatrix C₀ ε δc χ q S ξ
  have hγ_nn : 0 ≤ detGammaBoundElasticity C₀ ε δc ξ :=
    (frobeniusNorm_nonneg _).trans
      (elasticBilinear_frobeniusNorm_detElasticityMatrix_le C₀ hε hδ₀ hδ₁ χ q S hAmp ξ 0)
  have hcε : 0 < coercivityConst c₀ ε := by rw [coercivityConst_apply]; positivity
  let lr := (voigtEquiv.symm b).1
  let u := detHomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ lr.1 lr.2
  have hu := detHomogSolution_strainNorm_le Ω hΩ C₀ hc₀ hC₀ hε hδ₀ hδ₁ χ q S hAmp ξ lr.1 lr.2
  have hbound := row_sum_linearForm_sq_le_of_bdd Ω hΩ (hcb.2.1 Ω) hγ_nn
    (elasticBilinear_frobeniusNorm_detElasticityMatrix_le C₀ hε hδ₀ hδ₁ χ q S hAmp ξ) u hu
  calc ∑ a : Fin 6, detElasticLinearForm Ω hΩ C₀ ε δc χ q S ξ
          (voigtEquiv.symm a).1.1 (voigtEquiv.symm a).1.2 u ^ 2
      = ∑ a : Fin 6, (-∫ x in (Ω : Set Space3), ∑ p : Fin 3, ∑ q' : Fin 3,
          elasticityTensorOfMatrix (detElasticityMatrix C₀ ε δc χ q S ξ x)
            (voigtEquiv.symm a).1.1 (voigtEquiv.symm a).1.2 p q' *
            TauCeti.PDE.sobolevSymmStrainL (TauCeti.PDE.sobolevH10VecInclL u) p q' x) ^ 2 := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [detElasticLinearForm_apply]
    _ ≤ 2 * (volume (Ω : Set Space3)).toReal * detGammaBoundElasticity C₀ ε δc ξ ^ 2 *
          ((√2 * √((volume (Ω : Set Space3)).toReal) / coercivityConst c₀ ε) *
            detGammaBoundElasticity C₀ ε δc ξ) ^ 2 := hbound
    _ = 4 * (coercivityConst c₀ ε ^ 2)⁻¹ * (volume (Ω : Set Space3)).toReal ^ 2 *
          detGammaBoundElasticity C₀ ε δc ξ ^ 4 := by
        rw [div_eq_mul_inv, mul_pow, mul_pow, mul_pow, Real.sq_sqrt zero_le_two,
          Real.sq_sqrt ENNReal.toReal_nonneg, inv_pow]
        ring

private lemma sum_detElasticLinearForm_detHomogSolution_sq_le {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (C₀ : PosDefMatrix6) {c₀ ε δc : ℝ}
    (hc₀ : 0 < c₀)
    (hC₀ : ∀ ω : VoigtVec,
      c₀ * ‖ω‖ ^ 2 ≤ ⟪((C₀.1 : Matrix (Fin 6) (Fin 6) ℝ)).toEuclideanLin ω, ω⟫_ℝ)
    (hε : 0 < ε) (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (hAmp : 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q S.2 β' ^ 2) (ξ : XiCoord νh) :
    ∑ a : Fin 6, ∑ b : Fin 6,
        detElasticLinearForm Ω hΩ C₀ ε δc χ q S ξ
          (voigtEquiv.symm a).1.1 (voigtEquiv.symm a).1.2
          (detHomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ
            (voigtEquiv.symm b).1.1 (voigtEquiv.symm b).1.2) ^ 2 ≤
      84 * (coercivityConst c₀ ε ^ 2)⁻¹ * (volume (Ω : Set Space3)).toReal ^ 2 *
        detGammaBoundElasticity C₀ ε δc ξ ^ 4 := by
  have hγ_nn : 0 ≤ detGammaBoundElasticity C₀ ε δc ξ :=
    (frobeniusNorm_nonneg _).trans
      (elasticBilinear_frobeniusNorm_detElasticityMatrix_le C₀ hε hδ₀ hδ₁ χ q S hAmp ξ 0)
  rw [Finset.sum_comm]
  calc ∑ b : Fin 6, ∑ a : Fin 6, detElasticLinearForm Ω hΩ C₀ ε δc χ q S ξ
          (voigtEquiv.symm a).1.1 (voigtEquiv.symm a).1.2
          (detHomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ
            (voigtEquiv.symm b).1.1 (voigtEquiv.symm b).1.2) ^ 2
      ≤ ∑ _b : Fin 6, (4 * (coercivityConst c₀ ε ^ 2)⁻¹ * (volume (Ω : Set Space3)).toReal ^ 2 *
          detGammaBoundElasticity C₀ ε δc ξ ^ 4) :=
        Finset.sum_le_sum fun b _ ↦
          row_sum_detElasticLinearForm_sq_le Ω hΩ C₀ hc₀ hC₀ hε hδ₀ hδ₁ χ q S hAmp ξ b
    _ = 24 * (coercivityConst c₀ ε ^ 2)⁻¹ * (volume (Ω : Set Space3)).toReal ^ 2 *
          detGammaBoundElasticity C₀ ε δc ξ ^ 4 := by simp; ring
    _ ≤ 84 * (coercivityConst c₀ ε ^ 2)⁻¹ * (volume (Ω : Set Space3)).toReal ^ 2 *
          detGammaBoundElasticity C₀ ε δc ξ ^ 4 := by
        have hcε : 0 < coercivityConst c₀ ε := by rw [coercivityConst_apply]; positivity
        have hnonneg : 0 ≤ (coercivityConst c₀ ε ^ 2)⁻¹ * (volume (Ω : Set Space3)).toReal ^ 2 *
            detGammaBoundElasticity C₀ ε δc ξ ^ 4 := by positivity
        linarith

private lemma sum_integral_detElasticityMatrix_sq_le {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (C₀ : PosDefMatrix6) {ε δc : ℝ}
    (hε : 0 < ε) (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (hAmp : 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q S.2 β' ^ 2) (ξ : XiCoord νh) :
    ∑ a : Fin 6, ∑ b : Fin 6,
        (∫ x in (Ω : Set Space3), detElasticityMatrix C₀ ε δc χ q S ξ x a b) ^ 2 ≤
      (volume (Ω : Set Space3)).toReal ^ 2 * detGammaBoundElasticity C₀ ε δc ξ ^ 2 := by
  let μ := volume.restrict (Ω : Set Space3)
  have hfin : IsFiniteMeasure μ := ⟨by simpa [μ] using hΩ.measure_lt_top⟩
  have hcb := elasticBilinear_continuous_and_bdd_detElasticityMatrix C₀ ε δc χ q S ξ
  let g : Fin 6 → Fin 6 → Space3 → ℝ := fun a b x ↦ detElasticityMatrix C₀ ε δc χ q S ξ x a b
  have hg_lp : ∀ a b : Fin 6, MemLp (g a b) 2 μ := fun a b ↦
    MemLp.of_bound (hcb.1.matrix_elem a b).aestronglyMeasurable
      (detGammaBoundElasticity C₀ ε δc ξ) (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_entry_le_frobeniusNorm (detElasticityMatrix C₀ ε δc χ q S ξ x) a b).trans
          (elasticBilinear_frobeniusNorm_detElasticityMatrix_le C₀ hε hδ₀ hδ₁ χ q S hAmp ξ x))
  let oneLp : Lp ℝ 2 μ := Lp.const 2 μ (1 : ℝ)
  have h1norm : ‖oneLp‖ ^ 2 = (volume (Ω : Set Space3)).toReal := by
    rw [← Lp.integral_norm_sq_eq_norm_sq oneLp]
    have hae : (fun x ↦ ‖oneLp x‖ ^ 2) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
      filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ)] with x hx
      rw [hx, Function.const_apply, norm_one, one_pow]
    rw [integral_congr_ae hae, integral_const, Measure.real_def, Measure.restrict_apply_univ,
      smul_eq_mul, mul_one]
  have hcs : ∀ a b : Fin 6, (∫ x, g a b x ∂μ) ^ 2 ≤
      (volume (Ω : Set Space3)).toReal * ∫ x, g a b x ^ 2 ∂μ := fun a b ↦ by
    let G : Lp ℝ 2 μ := (hg_lp a b).toLp _
    have hinner : ∫ x, g a b x ∂μ = ⟪oneLp, G⟫_ℝ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_const 2 μ (1 : ℝ), (hg_lp a b).coeFn_toLp] with x h1 h2
      rw [h1, h2, Function.const_apply, RCLike.inner_apply, conj_trivial, mul_one]
    have hGnorm : ‖G‖ ^ 2 = ∫ x, g a b x ^ 2 ∂μ := by
      rw [← Lp.integral_norm_sq_eq_norm_sq G]; refine integral_congr_ae ?_
      filter_upwards [(hg_lp a b).coeFn_toLp] with x hx; rw [hx, Real.norm_eq_abs, sq_abs]
    have habs := abs_real_inner_le_norm oneLp G
    calc (∫ x, g a b x ∂μ) ^ 2
        = |⟪oneLp, G⟫_ℝ| ^ 2 := by rw [← hinner, sq_abs]
      _ ≤ (‖oneLp‖ * ‖G‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
      _ = ‖oneLp‖ ^ 2 * ‖G‖ ^ 2 := by ring
      _ = (volume (Ω : Set Space3)).toReal * ∫ x, g a b x ^ 2 ∂μ := by rw [h1norm, hGnorm]
  have hfrob_int : Integrable
      (fun x ↦ frobeniusNorm (detElasticityMatrix C₀ ε δc χ q S ξ x) ^ 2) μ := by
    have heq : (fun x ↦ frobeniusNorm (detElasticityMatrix C₀ ε δc χ q S ξ x) ^ 2) =
        fun x ↦ ∑ a : Fin 6, ∑ b : Fin 6, g a b x ^ 2 := by
      ext x; rw [frobeniusNorm_sq]
    rw [heq]
    exact integrable_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun b _ ↦
      (hg_lp a b).integrable_sq
  have hsum_int : (∑ a : Fin 6, ∑ b : Fin 6, ∫ x, g a b x ^ 2 ∂μ) =
      ∫ x, frobeniusNorm (detElasticityMatrix C₀ ε δc χ q S ξ x) ^ 2 ∂μ := by
    have h1 : ∀ a : Fin 6, (∑ b : Fin 6, ∫ x, g a b x ^ 2 ∂μ) =
        ∫ x, ∑ b : Fin 6, g a b x ^ 2 ∂μ := fun a ↦
      (integral_finsetSum Finset.univ fun b _ ↦ (hg_lp a b).integrable_sq).symm
    simp_rw [h1]
    rw [← integral_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b _ ↦ (hg_lp a b).integrable_sq]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ (frobeniusNorm_sq _).symm)
  calc ∑ a : Fin 6, ∑ b : Fin 6, (∫ x, g a b x ∂μ) ^ 2
      ≤ ∑ a : Fin 6, ∑ b : Fin 6, ((volume (Ω : Set Space3)).toReal * ∫ x, g a b x ^ 2 ∂μ) :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hcs a b
    _ = (volume (Ω : Set Space3)).toReal * ∑ a : Fin 6, ∑ b : Fin 6, ∫ x, g a b x ^ 2 ∂μ := by
        simp_rw [← Finset.mul_sum]
    _ = (volume (Ω : Set Space3)).toReal *
          ∫ x, frobeniusNorm (detElasticityMatrix C₀ ε δc χ q S ξ x) ^ 2 ∂μ := by rw [hsum_int]
    _ ≤ (volume (Ω : Set Space3)).toReal *
          ∫ _x in (Ω : Set Space3), detGammaBoundElasticity C₀ ε δc ξ ^ 2 := by
        refine mul_le_mul_of_nonneg_left
          (integral_mono hfrob_int (integrable_const _) fun x ↦ ?_) ENNReal.toReal_nonneg
        exact pow_le_pow_left₀ (frobeniusNorm_nonneg _)
          (elasticBilinear_frobeniusNorm_detElasticityMatrix_le C₀ hε hδ₀ hδ₁ χ q S hAmp ξ x) 2
    _ = (volume (Ω : Set Space3)).toReal ^ 2 * detGammaBoundElasticity C₀ ε δc ξ ^ 2 := by
        rw [integral_const, Measure.real_def, Measure.restrict_apply_univ, smul_eq_mul]; ring

/-- Deterministic eigenvalue Frobenius bound for **Corollary 2** (`manuscriptArXiv.tex:1172`):
`∑_{k=1}⁶ λ_k(S, ξ)² ≤ 168 c̲_ε⁻² γ_ℂ(ξ)⁴ + 2 γ_ℂ(ξ)²`. -/
theorem sum_detEffectiveEigenvalues_sq_le {νh : ℕ} (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (hΩ_ne : (Ω : Set Space3).Nonempty)
    (C₀ : PosDefMatrix6) {c₀ ε δc : ℝ} (hc₀ : 0 < c₀)
    (hC₀ : ∀ ω : VoigtVec,
      c₀ * ‖ω‖ ^ 2 ≤ ⟪((C₀.1 : Matrix (Fin 6) (Fin 6) ℝ)).toEuclideanLin ω, ω⟫_ℝ)
    (hε : 0 < ε) (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    (q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ) (S : SpectrumParam νh)
    (hAmp : 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q S.2 β' ^ 2) (ξ : XiCoord νh) :
    ∑ k : Fin 6, detEffectiveEigenvalues Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q S ξ k ^ 2 ≤
      168 * (coercivityConst c₀ ε ^ 2)⁻¹ * detGammaBoundElasticity C₀ ε δc ξ ^ 4 +
        2 * detGammaBoundElasticity C₀ ε δc ξ ^ 2 := by
  let vol : ℝ := (volume (Ω : Set Space3)).toReal
  have hvol_pos : 0 < vol := volume_pos_of_isOpen_nonempty Ω hΩ hΩ_ne
  let L : Fin 6 → Fin 6 → ℝ := fun a b ↦
    detElasticLinearForm Ω hΩ C₀ ε δc χ q S ξ
      (voigtEquiv.symm a).1.1 (voigtEquiv.symm a).1.2
      (detHomogSolution Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ
        (voigtEquiv.symm b).1.1 (voigtEquiv.symm b).1.2)
  let I : Fin 6 → Fin 6 → ℝ := fun a b ↦
    ∫ x in (Ω : Set Space3), detElasticityMatrix C₀ ε δc χ q S ξ x a b
  have hceff : ∀ a b : Fin 6,
      detEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ a b =
        -vol⁻¹ * L a b + vol⁻¹ * I a b := fun a b ↦ by
    rw [detEffectiveMatrix_apply, detEffectiveTensor_eq_sub_linearForm_add_integral]
    congr 2
    dsimp only [I]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only
    rw [elasticityTensorOfMatrix_apply,
      voigtPair_of_le (voigtEquiv.symm a).2, voigtPair_of_le (voigtEquiv.symm b).2,
      voigtEquiv.apply_symm_apply, voigtEquiv.apply_symm_apply]
  have hpt : ∀ a b : Fin 6,
      detEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ a b ^ 2 ≤
        2 * vol⁻¹ ^ 2 * (L a b ^ 2 + I a b ^ 2) := fun a b ↦ by
    rw [hceff a b]
    have hsq : (-vol⁻¹ * L a b + vol⁻¹ * I a b) ^ 2 = vol⁻¹ ^ 2 * (-L a b + I a b) ^ 2 := by ring
    rw [hsq]
    have h2 : (-L a b + I a b) ^ 2 ≤ 2 * (L a b ^ 2 + I a b ^ 2) := by
      linarith [sq_nonneg (L a b + I a b)]
    nlinarith [sq_nonneg vol⁻¹]
  have hsumL := sum_detElasticLinearForm_detHomogSolution_sq_le Ω hΩ C₀ hc₀ hC₀ hε hδ₀ hδ₁ χ q S
    hAmp ξ
  have hsumI := sum_integral_detElasticityMatrix_sq_le Ω hΩ C₀ hε hδ₀ hδ₁ χ q S hAmp ξ
  rw [sum_detEffectiveEigenvalues_sq, frobeniusNorm_sq]
  calc ∑ a : Fin 6, ∑ b : Fin 6, detEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q S ξ a b ^ 2
      ≤ ∑ a : Fin 6, ∑ b : Fin 6, 2 * vol⁻¹ ^ 2 * (L a b ^ 2 + I a b ^ 2) :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hpt a b
    _ = 2 * vol⁻¹ ^ 2 * ((∑ a : Fin 6, ∑ b : Fin 6, L a b ^ 2) +
          ∑ a : Fin 6, ∑ b : Fin 6, I a b ^ 2) := by
        simp_rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 2 * vol⁻¹ ^ 2 *
          (84 * (coercivityConst c₀ ε ^ 2)⁻¹ * vol ^ 2 * detGammaBoundElasticity C₀ ε δc ξ ^ 4 +
            vol ^ 2 * detGammaBoundElasticity C₀ ε δc ξ ^ 2) :=
        mul_le_mul_of_nonneg_left (add_le_add hsumL hsumI) (by positivity)
    _ = 168 * (coercivityConst c₀ ε ^ 2)⁻¹ * detGammaBoundElasticity C₀ ε δc ξ ^ 4 +
          2 * detGammaBoundElasticity C₀ ε δc ξ ^ 2 := by
        have hvol_ne : vol ≠ 0 := hvol_pos.ne'
        field_simp
        ring

/-- Second-order `L²(P)` integrability of the random ordered eigenvalue vector `Λ̃` (`Eq. (71)`). -/
theorem memLp_uncertainEffectiveEigenvalues {νh : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {P : Measure Θ} [IsFiniteMeasure P] (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (hΩ_ne : (Ω : Set Space3).Nonempty)
    (C₀ : PosDefMatrix6) {c₀ ε δc : ℝ} (hc₀ : 0 < c₀)
    (hC₀ : ∀ ω : VoigtVec,
      c₀ * ‖ω‖ ^ 2 ≤ ⟪((C₀.1 : Matrix (Fin 6) (Fin 6) ℝ)).toEuclideanLin ω, ω⟫_ℝ)
    (hε : 0 < ε) (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    {q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ}
    (hq : ∀ βh, ContinuousOn (q βh) (paramSpaceY νh))
    (hAmpY : ∀ y ∈ paramSpaceY νh, 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q y β' ^ 2)
    {wMin wMax : Fin 3 → ℝ} (hwMin : ∀ j : Fin 3, 0 < wMin j)
    {S_rv : Θ → SpectrumParam νh} (hS_meas : AEMeasurable S_rv P)
    (hS_mem : ∀ᵐ ω ∂P, S_rv ω ∈ paramSpaceS νh wMin wMax)
    {Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ}
    (hΨ : ∀ mn β, pdf.IsUniform (Ψ mn β) (Icc 0 1) P)
    (hΦ : ∀ mn β, pdf.IsUniform (Φ mn β) (Icc 0 (2 * Real.pi)) P) :
    MemLp (fun ω ↦ WithLp.toLp 2
      (uncertainEffectiveEigenvalues Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q S_rv Ψ Φ ω)) 2 P := by
  have haesm_raw := aestronglyMeasurable_uncertainEffectiveEigenvalues Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ
    hq hAmpY hwMin hS_meas hS_mem hΨ hΦ
  have hcont_toLp : Continuous (WithLp.toLp 2 : (Fin 6 → ℝ) → VoigtVec) :=
    (EuclideanSpace.equiv (Fin 6) ℝ).symm.continuous
  have haesm : AEStronglyMeasurable (fun ω ↦ WithLp.toLp 2
      (uncertainEffectiveEigenvalues Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q S_rv Ψ Φ ω)) P :=
    hcont_toLp.comp_aestronglyMeasurable haesm_raw
  have hγ_mem := memLp_gammaBoundElasticityRV_four C₀ (Φ := Φ) hε hδ₀ hδ₁ hΨ
  have hint_rhs : Integrable (fun ω ↦
      168 * (coercivityConst c₀ ε ^ 2)⁻¹ * gammaBoundElasticityRV C₀ ε δc Ψ Φ ω ^ 4 +
        2 * gammaBoundElasticityRV C₀ ε δc Ψ Φ ω ^ 2) P :=
    (hγ_mem.2.2.2.2.const_mul _).add (hγ_mem.2.2.2.1.const_mul _)
  have hint_sq : Integrable (fun ω ↦ ‖WithLp.toLp 2
      (uncertainEffectiveEigenvalues Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q S_rv Ψ Φ ω)‖ ^ 2) P := by
    refine hint_rhs.mono' (haesm.norm.pow 2) ?_
    filter_upwards [hS_mem] with ω hS
    rw [Real.norm_of_nonneg (sq_nonneg _), PiLp.norm_sq_eq_of_L2]
    simp_rw [Real.norm_eq_abs, sq_abs, uncertainEffectiveEigenvalues_def,
      gammaBoundElasticityRV_def]
    exact sum_detEffectiveEigenvalues_sq_le Ω hΩ hΩ_ne C₀ hc₀ hC₀ hε hδ₀ hδ₁ χ q (S_rv ω)
      (hAmpY _ ((mem_paramSpaceS_iff _ _ _ _).mp hS).2) (xiRandomVec Ψ Φ ω)
  exact (memLp_two_iff_integrable_sq_norm haesm).mpr hint_sq

/-- **Corollary 2**: under Proposition 5 and the random
spectrum model `S(ω) ∈ 𝒞_S` a.s., `Λ̃` and `[ℂ̃^{eff}]` belong to `L²(P)`,
`E{‖Λ̃‖₂²} = γ_λ² ≤ 168 c̲_ε⁻² E{Γ_ℂ⁴} + 2 E{Γ_ℂ²} < ∞`, and `0 < c̲_ε ≤ E{Λ̃₁}`. -/
theorem corollary2_uncertainEffectiveEigenvalues {νh : ℕ} {Θ : Type*} [MeasurableSpace Θ]
    {P : Measure Θ} [IsProbabilityMeasure P] (Ω : Opens Space3)
    (hΩ : Bornology.IsBounded (Ω : Set Space3)) (hΩ_ne : (Ω : Set Space3).Nonempty)
    (C₀ : PosDefMatrix6) {c₀ ε δc : ℝ} (hc₀ : 0 < c₀)
    (hC₀ : ∀ ω : VoigtVec,
      c₀ * ‖ω‖ ^ 2 ≤ ⟪((C₀.1 : Matrix (Fin 6) (Fin 6) ℝ)).toEuclideanLin ω, ω⟫_ℝ)
    (hε : 0 < ε) (hδ₀ : 0 < δc) (hδ₁ : δc < √(7 / 11)) (χ : Space3 → ℝ)
    {q : HalfSpectralGrid νh → Matrix (Fin 3) (Fin νh) ℝ → ℝ}
    (hq : ∀ βh, ContinuousOn (q βh) (paramSpaceY νh))
    (hAmpY : ∀ y ∈ paramSpaceY νh, 0 < ∑ β' : SpectralGrid νh, fullAmplitude χ q y β' ^ 2)
    {wMin wMax : Fin 3 → ℝ} (hwMin : ∀ j : Fin 3, 0 < wMin j)
    {S_rv : Θ → SpectrumParam νh} (hS_meas : AEMeasurable S_rv P)
    (hS_mem : ∀ᵐ ω ∂P, S_rv ω ∈ paramSpaceS νh wMin wMax)
    {Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid νh → Θ → ℝ}
    (hΨ : ∀ mn β, pdf.IsUniform (Ψ mn β) (Icc 0 1) P)
    (hΦ : ∀ mn β, pdf.IsUniform (Φ mn β) (Icc 0 (2 * Real.pi)) P) :
    let Λunc := uncertainEffectiveEigenvalues Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q S_rv Ψ Φ;
    let ΛuncVec : Θ → VoigtVec := fun ω ↦ WithLp.toLp 2 (Λunc ω);
    MemLp ΛuncVec 2 P ∧
      (∀ a b : Fin 6,
        MemLp (fun ω ↦ uncertainEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q S_rv Ψ Φ ω a b) 2 P) ∧
      Integrable (fun ω ↦
        frobeniusNorm (uncertainEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q S_rv Ψ Φ ω) ^ 2) P ∧
      ∫ ω, ‖ΛuncVec ω‖ ^ 2 ∂P ≤
        168 * (coercivityConst c₀ ε ^ 2)⁻¹ * ∫ ω, gammaBoundElasticityRV C₀ ε δc Ψ Φ ω ^ 4 ∂P +
          2 * ∫ ω, gammaBoundElasticityRV C₀ ε δc Ψ Φ ω ^ 2 ∂P ∧
      (∃ gammaLam : ℝ, 0 ≤ gammaLam ∧ ∫ ω, ‖ΛuncVec ω‖ ^ 2 ∂P = gammaLam ^ 2) ∧
      Integrable (fun ω ↦ Λunc ω 0) P ∧
      0 < coercivityConst c₀ ε ∧
      coercivityConst c₀ ε ≤ ∫ ω, Λunc ω 0 ∂P := by
  dsimp only
  let Λunc := uncertainEffectiveEigenvalues Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q S_rv Ψ Φ
  let ΛuncVec : Θ → VoigtVec := fun ω ↦ WithLp.toLp 2 (Λunc ω)
  have hΛ_lp := memLp_uncertainEffectiveEigenvalues Ω hΩ hΩ_ne C₀ hc₀ hC₀ hε hδ₀ hδ₁ χ hq hAmpY
    hwMin hS_meas hS_mem hΨ hΦ
  have hM_aesm := aestronglyMeasurable_uncertainEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ hq hAmpY hwMin
    hS_meas hS_mem hΨ hΦ
  have hsq_eq : ∀ ω,
      frobeniusNorm (uncertainEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q S_rv Ψ Φ ω) ^ 2 =
      ‖WithLp.toLp 2 (uncertainEffectiveEigenvalues Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q S_rv Ψ Φ ω)‖ ^ 2 :=
    fun ω ↦ by
      rw [uncertainEffectiveMatrix_def,
        ← sum_detEffectiveEigenvalues_sq Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q (S_rv ω)
          (xiRandomVec Ψ Φ ω),
        PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
      exact congrArg (· ^ 2)
        (congrFun (uncertainEffectiveEigenvalues_def Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q S_rv Ψ Φ
          ω).symm k)
  have hnorm_eq : ∀ ω, frobeniusNorm (uncertainEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q S_rv Ψ Φ ω) =
      ‖WithLp.toLp 2 (uncertainEffectiveEigenvalues Ω hΩ hΩ_ne C₀ hε hδ₀ hδ₁ χ q S_rv Ψ Φ ω)‖ :=
    fun ω ↦ le_antisymm (le_of_sq_le_sq (hsq_eq ω).le (norm_nonneg _))
      (le_of_sq_le_sq (hsq_eq ω).ge (frobeniusNorm_nonneg _))
  have hM_lp : ∀ a b : Fin 6,
      MemLp (fun ω ↦ uncertainEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q S_rv Ψ Φ ω a b) 2 P :=
    fun a b ↦ by
      have hab_aesm : AEStronglyMeasurable
          (fun ω ↦ uncertainEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q S_rv Ψ Φ ω a b) P :=
        (continuous_id.matrix_elem a b).comp_aestronglyMeasurable hM_aesm
      refine hΛ_lp.mono hab_aesm (Eventually.of_forall fun ω ↦ ?_)
      rw [← hnorm_eq ω, Real.norm_eq_abs]
      exact abs_entry_le_frobeniusNorm _ a b
  have hF_int : Integrable (fun ω ↦
      frobeniusNorm (uncertainEffectiveMatrix Ω hΩ C₀ hε hδ₀ hδ₁ χ q S_rv Ψ Φ ω) ^ 2) P :=
    hΛ_lp.norm.integrable_sq.congr (Eventually.of_forall fun ω ↦ (hsq_eq ω).symm)
  have hγ_mem := memLp_gammaBoundElasticityRV_four C₀ (Φ := Φ) hε hδ₀ hδ₁ hΨ
  have hint_rhs : Integrable (fun ω ↦
      168 * (coercivityConst c₀ ε ^ 2)⁻¹ * gammaBoundElasticityRV C₀ ε δc Ψ Φ ω ^ 4 +
        2 * gammaBoundElasticityRV C₀ ε δc Ψ Φ ω ^ 2) P :=
    (hγ_mem.2.2.2.2.const_mul _).add (hγ_mem.2.2.2.1.const_mul _)
  have hbd : ∫ ω, ‖ΛuncVec ω‖ ^ 2 ∂P ≤
      168 * (coercivityConst c₀ ε ^ 2)⁻¹ * ∫ ω, gammaBoundElasticityRV C₀ ε δc Ψ Φ ω ^ 4 ∂P +
        2 * ∫ ω, gammaBoundElasticityRV C₀ ε δc Ψ Φ ω ^ 2 ∂P := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hγ_mem.2.2.2.2.const_mul _) (hγ_mem.2.2.2.1.const_mul _)]
    refine integral_mono_ae hΛ_lp.norm.integrable_sq hint_rhs ?_
    filter_upwards [hS_mem] with ω hS
    rw [PiLp.norm_sq_eq_of_L2]
    dsimp only [ΛuncVec, Λunc]
    simp_rw [Real.norm_eq_abs, sq_abs, uncertainEffectiveEigenvalues_def,
      gammaBoundElasticityRV_def]
    exact sum_detEffectiveEigenvalues_sq_le Ω hΩ hΩ_ne C₀ hc₀ hC₀ hε hδ₀ hδ₁ χ q (S_rv ω)
      (hAmpY _ ((mem_paramSpaceS_iff _ _ _ _).mp hS).2) (xiRandomVec Ψ Φ ω)
  have hΛ0_int : Integrable (fun ω ↦ Λunc ω 0) P := by
    have hΛ0_aesm : AEStronglyMeasurable (fun ω ↦ Λunc ω 0) P :=
      (PiLp.continuous_apply 2 (fun _ : Fin 6 ↦ ℝ) 0).comp_aestronglyMeasurable
        hΛ_lp.aestronglyMeasurable
    refine (hΛ_lp.norm.integrable one_le_two).mono' hΛ0_aesm (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [sq_abs, PiLp.norm_sq_eq_of_L2]
    have h0 := Finset.single_le_sum
      (f := fun k : Fin 6 ↦ ‖(WithLp.toLp 2 (Λunc ω)) k‖ ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ (0 : Fin 6))
    simpa [Real.norm_eq_abs, sq_abs] using h0
  have hcε : 0 < coercivityConst c₀ ε := by rw [coercivityConst_apply]; positivity
  have hΛ0_ge : coercivityConst c₀ ε ≤ ∫ ω, Λunc ω 0 ∂P := by
    calc coercivityConst c₀ ε
        = ∫ _ω, coercivityConst c₀ ε ∂P := by
          rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      _ ≤ ∫ ω, Λunc ω 0 ∂P := by
          refine integral_mono (integrable_const _) hΛ0_int fun ω ↦ ?_
          dsimp only [Λunc]
          rw [uncertainEffectiveEigenvalues_def]
          exact detEffectiveEigenvalues_ge_coercivityConst Ω hΩ hΩ_ne C₀ hc₀ hC₀ hε hδ₀ hδ₁ χ q
            (S_rv ω) (xiRandomVec Ψ Φ ω) 0
  refine ⟨hΛ_lp, hM_lp, hF_int, hbd,
    ⟨√(∫ ω, ‖ΛuncVec ω‖ ^ 2 ∂P), Real.sqrt_nonneg _,
      (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm⟩,
    hΛ0_int, hcε, hΛ0_ge⟩

/-! ### 2. Section 5.6: Monte Carlo Eigenvalue Convergence (`Eq. (72)`) -/

/-- Strict positivity `0 < ‖[C̲]‖_F` of the Frobenius norm of any `C₀ ∈ 𝕄₆⁺`. -/
theorem frobeniusNorm_pos_of_posDefMatrix6 (C₀ : PosDefMatrix6) :
    0 < frobeniusNorm (C₀.1 : Matrix (Fin 6) (Fin 6) ℝ) := by
  have htr : 0 < ((C₀.1 : Matrix (Fin 6) (Fin 6) ℝ)).trace := trace_pos_of_posDefMatrix6 C₀
  have hne : (C₀.1 : Matrix (Fin 6) (Fin 6) ℝ) ≠ 0 := fun h0 ↦ by
    rw [h0, Matrix.trace_zero] at htr; exact lt_irrefl 0 htr
  have hex : ∃ i j : Fin 6, (C₀.1 : Matrix (Fin 6) (Fin 6) ℝ) i j ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (Matrix.ext h)
  rcases hex with ⟨i, j, hij⟩
  have hpos : 0 < frobeniusNorm (C₀.1 : Matrix (Fin 6) (Fin 6) ℝ) ^ 2 := by
    rw [frobeniusNorm_sq]
    refine lt_of_lt_of_le (sq_pos_of_ne_zero hij) ?_
    exact (Finset.single_le_sum (f := fun b ↦ (C₀.1 : Matrix (Fin 6) (Fin 6) ℝ) i b ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun a ↦ ∑ b : Fin 6, (C₀.1 : Matrix (Fin 6) (Fin 6) ℝ) a b ^ 2)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
  by_contra hle
  push Not at hle
  have hzero : frobeniusNorm (C₀.1 : Matrix (Fin 6) (Fin 6) ℝ) = 0 :=
    le_antisymm hle (frobeniusNorm_nonneg _)
  rw [hzero, zero_pow two_ne_zero] at hpos
  exact lt_irrefl 0 hpos

/-- Monte Carlo eigenvalue mean-square convergence diagnostic function:
`conv(κ_sim) = ‖[C̲]‖_F⁻¹ (κ_sim⁻¹ ∑_{κ=1}^{κ_sim} ‖λ(s^κ, ξ^κ)‖₂²)^{1/2}`. -/
def mcEigenvalueConvergence (C₀ : PosDefMatrix6) (κSim : ℕ)
    (Λsamp : Fin κSim → Fin 6 → ℝ) : ℝ :=
  (frobeniusNorm (C₀.1 : Matrix (Fin 6) (Fin 6) ℝ))⁻¹ *
    √((κSim : ℝ)⁻¹ * ∑ κ : Fin κSim, ∑ k : Fin 6, Λsamp κ k ^ 2)

theorem mcEigenvalueConvergence_def (C₀ : PosDefMatrix6) (κSim : ℕ)
    (Λsamp : Fin κSim → Fin 6 → ℝ) :
    mcEigenvalueConvergence C₀ κSim Λsamp =
      (frobeniusNorm (C₀.1 : Matrix (Fin 6) (Fin 6) ℝ))⁻¹ *
        √((κSim : ℝ)⁻¹ * ∑ κ : Fin κSim, ∑ k : Fin 6, Λsamp κ k ^ 2) := by
  unfold mcEigenvalueConvergence; rfl

/-- Nonnegativity `0 ≤ conv(κ_sim)`. -/
theorem mcEigenvalueConvergence_nonneg (C₀ : PosDefMatrix6) (κSim : ℕ)
    (Λsamp : Fin κSim → Fin 6 → ℝ) : 0 ≤ mcEigenvalueConvergence C₀ κSim Λsamp := by
  rw [mcEigenvalueConvergence_def]
  exact mul_nonneg (inv_nonneg.mpr (frobeniusNorm_nonneg _)) (Real.sqrt_nonneg _)

/-- Strict positivity `0 < conv(κ_sim)` for `0 < κ_sim` and positive eigenvalues. -/
theorem mcEigenvalueConvergence_pos (C₀ : PosDefMatrix6) {κSim : ℕ} (hκ : 0 < κSim)
    {Λsamp : Fin κSim → Fin 6 → ℝ} (hpos : ∀ κ k, 0 < Λsamp κ k) :
    0 < mcEigenvalueConvergence C₀ κSim Λsamp := by
  rw [mcEigenvalueConvergence_def]
  refine mul_pos (inv_pos.mpr (frobeniusNorm_pos_of_posDefMatrix6 C₀)) (Real.sqrt_pos.mpr ?_)
  have hsum : 0 < ∑ κ : Fin κSim, ∑ k : Fin 6, Λsamp κ k ^ 2 :=
    Finset.sum_pos (fun κ _ ↦ Finset.sum_pos (fun k _ ↦ sq_pos_of_pos (hpos κ k))
      Finset.univ_nonempty) ⟨⟨0, hκ⟩, Finset.mem_univ _⟩
  exact mul_pos (inv_pos.mpr (Nat.cast_pos.mpr hκ)) hsum

/-- Squared Monte Carlo convergence identity `conv(κ_sim)²`. -/
theorem mcEigenvalueConvergence_sq (C₀ : PosDefMatrix6) (κSim : ℕ)
    (Λsamp : Fin κSim → Fin 6 → ℝ) :
    mcEigenvalueConvergence C₀ κSim Λsamp ^ 2 =
      (frobeniusNorm (C₀.1 : Matrix (Fin 6) (Fin 6) ℝ) ^ 2)⁻¹ *
        ((κSim : ℝ)⁻¹ * ∑ κ : Fin κSim, ∑ k : Fin 6, Λsamp κ k ^ 2) := by
  rw [mcEigenvalueConvergence_def, mul_pow, inv_pow, Real.sq_sqrt]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Unbiasedness `E{conv(κ_sim)²} = ‖[C̲]‖_F⁻² E{‖Λ̃‖₂²}` for finite Monte Carlo sample size
`0 < κ_sim` with equal second-moment expectations. -/
theorem integral_mcEigenvalueConvergence_sq_eq {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    (C₀ : PosDefMatrix6) {κSim : ℕ} (hκ : 0 < κSim)
    (Λκ : Fin κSim → Θ → Fin 6 → ℝ) {E_sq : ℝ}
    (hInt : ∀ κ : Fin κSim, Integrable (fun ω ↦ ∑ k : Fin 6, Λκ κ ω k ^ 2) P)
    (hExp : ∀ κ : Fin κSim, ∫ ω, ∑ k : Fin 6, Λκ κ ω k ^ 2 ∂P = E_sq) :
    ∫ ω, mcEigenvalueConvergence C₀ κSim (fun κ ↦ Λκ κ ω) ^ 2 ∂P =
      (frobeniusNorm (C₀.1 : Matrix (Fin 6) (Fin 6) ℝ) ^ 2)⁻¹ * E_sq := by
  simp_rw [mcEigenvalueConvergence_sq]
  rw [integral_const_mul, integral_const_mul, integral_finsetSum Finset.univ fun κ _ ↦ hInt κ]
  simp_rw [hExp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hκ_ne : (κSim : ℝ) ≠ 0 := (Nat.cast_pos.mpr hκ).ne'
  field_simp

/-- Strong law convergence `conv(κ_sim) → ‖[C̲]‖_F⁻¹ γ_λ` a.s. as `κ_sim → ∞` for i.i.d.
second-order eigenvalue realizations (`\label{eq:eq72}`, Corollary 2 + Section 5.6). -/
theorem ae_tendsto_mcEigenvalueConvergence {Θ : Type*} [MeasurableSpace Θ] {P : Measure Θ}
    (C₀ : PosDefMatrix6) (Λseq : ℕ → Θ → Fin 6 → ℝ)
    (hInt : Integrable (fun ω ↦ ∑ k : Fin 6, Λseq 0 ω k ^ 2) P)
    (hIndep : Pairwise fun κ₁ κ₂ ↦
      IndepFun (fun ω ↦ ∑ k : Fin 6, Λseq κ₁ ω k ^ 2)
        (fun ω ↦ ∑ k : Fin 6, Λseq κ₂ ω k ^ 2) P)
    (hIdent : ∀ κ : ℕ, IdentDistrib (fun ω ↦ ∑ k : Fin 6, Λseq κ ω k ^ 2)
      (fun ω ↦ ∑ k : Fin 6, Λseq 0 ω k ^ 2) P P) :
    ∀ᵐ ω ∂P, Tendsto
      (fun κSim : ℕ ↦ mcEigenvalueConvergence C₀ κSim (fun κ ↦ Λseq κ.1 ω))
      atTop (𝓝 ((frobeniusNorm (C₀.1 : Matrix (Fin 6) (Fin 6) ℝ))⁻¹ *
        √(∫ ω', ∑ k : Fin 6, Λseq 0 ω' k ^ 2 ∂P))) := by
  have hslln := ProbabilityTheory.strong_law_ae_real
    (fun κ ω ↦ ∑ k : Fin 6, Λseq κ ω k ^ 2) hInt hIndep hIdent
  have hcont : Continuous fun x : ℝ ↦
      (frobeniusNorm (C₀.1 : Matrix (Fin 6) (Fin 6) ℝ))⁻¹ * √x := by fun_prop
  filter_upwards [hslln] with ω hω
  have hcomp := (hcont.tendsto _).comp hω
  refine hcomp.congr fun κSim ↦ ?_
  dsimp only [Function.comp_apply]
  rw [mcEigenvalueConvergence_def, div_eq_inv_mul,
    ← Fin.sum_univ_eq_sum_range (fun κ ↦ ∑ k : Fin 6, Λseq κ ω k ^ 2) κSim]

/-! ### 3. Section 6: Unit Cube, Orthotropic Matrix, Uniform `W`, and RVE `P(η)` (`Eq. (73)`) -/

/-- Open unit cube domain `Ω = (0, 1)³ ⊆ ℝ³` of Section 6 (`manuscriptArXiv.tex:1194`). -/
def section6Domain : Opens Space3 where
  carrier := {x : Space3 | ∀ j : Fin 3, x j ∈ Ioo (0 : ℝ) 1}
  is_open' := by
    rw [show {x : Space3 | ∀ j : Fin 3, x j ∈ Ioo (0 : ℝ) 1} =
        ⋂ j : Fin 3, (fun x : Space3 ↦ x j) ⁻¹' Ioo (0 : ℝ) 1 by
      ext x; simp]
    exact isOpen_iInter_of_finite fun j ↦
      isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j)

theorem mem_section6Domain_iff (x : Space3) :
    x ∈ (section6Domain : Set Space3) ↔ ∀ j : Fin 3, x j ∈ Ioo (0 : ℝ) 1 := by
  rfl

/-- Boundedness of the Section 6 domain `Ω = (0, 1)³`. -/
theorem isBounded_section6Domain : Bornology.IsBounded (section6Domain : Set Space3) := by
  refine (Metric.isBounded_iff_subset_ball 0).mpr ⟨3, fun x hx ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  refine lt_of_pow_lt_pow_left₀ 2 (by positivity) ?_
  rw [PiLp.norm_sq_eq_of_L2]
  have hsum : ∑ i : Fin 3, ‖x i‖ ^ 2 < 3 := by
    calc ∑ i : Fin 3, ‖x i‖ ^ 2
        < ∑ _i : Fin 3, (1 : ℝ) := by
          refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨0, Finset.mem_univ _, ?_⟩
          · have hxi := (mem_section6Domain_iff x).mp hx i
            rw [Real.norm_of_nonneg hxi.1.le]
            exact ((sq_lt_one_iff_abs_lt_one _).mpr
              (abs_lt.mpr ⟨by linarith [hxi.1], hxi.2⟩)).le
          · have hx0 := (mem_section6Domain_iff x).mp hx 0
            rw [Real.norm_of_nonneg hx0.1.le]
            exact (sq_lt_one_iff_abs_lt_one _).mpr (abs_lt.mpr ⟨by linarith [hx0.1], hx0.2⟩)
      _ = 3 := by norm_num
  linarith

/-- Nonemptiness of the Section 6 domain `Ω = (0, 1)³`. -/
theorem nonempty_section6Domain : (section6Domain : Set Space3).Nonempty :=
  ⟨WithLp.toLp 2 fun _ ↦ (1 / 2 : ℝ), fun _ ↦ ⟨by norm_num, by norm_num⟩⟩

/-- Unit Lebesgue volume `volume (Ω) = 1` of the Section 6 domain `Ω = (0, 1)³`. -/
theorem volume_section6Domain : volume (section6Domain : Set Space3) = 1 := by
  let e : Space3 ≃ᵐ (Fin 3 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  let box : Set (Fin 3 → ℝ) := Set.univ.pi fun _ ↦ Ioo (0 : ℝ) 1
  have hpre : e ⁻¹' box = (section6Domain : Set Space3) := by
    ext x
    simp only [e, box, Set.mem_preimage, Set.mem_univ_pi, MeasurableEquiv.toLp_symm_apply]
    exact (mem_section6Domain_iff x).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hbox_meas : MeasurableSet box :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  rw [← hpre, hmp.measure_preimage hbox_meas.nullMeasurableSet]
  dsimp only [box]
  rw [Real.volume_pi_Ioo]
  simp

/-- Orthotropic Voigt compliance matrix `[C̲]⁻¹` of Section 6(i) (`manuscriptArXiv.tex:1194`) with
`E₁ = 10¹⁰`, `E₂ = 5 × 10⁹`, `E₃ = 10⁹`, `ν₂₃ = 0.25`, `ν₃₁ = 0.15`, `ν₁₂ = 0.1`, parameterized by
positive shear moduli `(G₂₃, G₃₁, G₁₂)` (in SI units). -/
def section6ComplianceMatrix (G23 G31 G12 : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of fun i j ↦ match i.1, j.1 with
    | 0, 0 => (10 : ℝ)⁻¹ ^ 10
    | 0, 1 | 1, 0 => -(1 : ℝ) / 10 ^ 11
    | 0, 2 | 2, 0 => -(3 : ℝ) / (2 * 10 ^ 10)
    | 1, 1 => (2 : ℝ) / 10 ^ 10
    | 1, 2 | 2, 1 => -(1 : ℝ) / (2 * 10 ^ 10)
    | 2, 2 => (10 : ℝ)⁻¹ ^ 9
    | 3, 3 => G23⁻¹
    | 4, 4 => G31⁻¹
    | 5, 5 => G12⁻¹
    | _, _ => 0

theorem section6ComplianceMatrix_isSymm (G23 G31 G12 : ℝ) :
    (section6ComplianceMatrix G23 G31 G12).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Exact compliance matrix entries matching `E₁ = 10¹⁰, E₂ = 0.5×10¹⁰, E₃ = 0.1×10¹⁰`,
`ν₂₃ = 0.25, ν₃₁ = 0.15, ν₁₂ = 0.1`. -/
theorem section6ComplianceMatrix_entries (G23 G31 G12 : ℝ) :
    section6ComplianceMatrix G23 G31 G12 0 0 = (10 ^ 10 : ℝ)⁻¹ ∧
      section6ComplianceMatrix G23 G31 G12 1 1 = ((0.5 : ℝ) * 10 ^ 10)⁻¹ ∧
      section6ComplianceMatrix G23 G31 G12 2 2 = ((0.1 : ℝ) * 10 ^ 10)⁻¹ ∧
      section6ComplianceMatrix G23 G31 G12 0 1 = -(0.1 : ℝ) / 10 ^ 10 ∧
      section6ComplianceMatrix G23 G31 G12 0 2 = -(0.15 : ℝ) / ((0.1 : ℝ) * 10 ^ 10) ∧
      section6ComplianceMatrix G23 G31 G12 1 2 = -(0.25 : ℝ) / ((0.5 : ℝ) * 10 ^ 10) ∧
      section6ComplianceMatrix G23 G31 G12 3 3 = G23⁻¹ ∧
      section6ComplianceMatrix G23 G31 G12 4 4 = G31⁻¹ ∧
      section6ComplianceMatrix G23 G31 G12 5 5 = G12⁻¹ := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl⟩ <;>
    · simp only [section6ComplianceMatrix, Matrix.of_apply]; norm_num

/-- Positive definiteness of the Section 6 orthotropic compliance matrix for all
`G₂₃, G₃₁, G₁₂ > 0`. -/
theorem posDef_section6ComplianceMatrix {G23 G31 G12 : ℝ} (h23 : 0 < G23) (h31 : 0 < G31)
    (h12 : 0 < G12) : (section6ComplianceMatrix G23 G31 G12).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (section6ComplianceMatrix_isSymm G23 G31 G12)
    fun v hv ↦ ?_
  have hid : star v ⬝ᵥ (section6ComplianceMatrix G23 G31 G12 *ᵥ v) =
      (10 : ℝ)⁻¹ ^ 10 * ((v 0 - (1 / 10) * v 1 - (3 / 2) * v 2) ^ 2 +
        (199 / 100) * (v 1 - (65 / 199) * v 2) ^ 2 + (1500 / 199) * v 2 ^ 2) +
      G23⁻¹ * v 3 ^ 2 + G31⁻¹ * v 4 ^ 2 + G12⁻¹ * v 5 ^ 2 := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_six,
      section6ComplianceMatrix, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    ring
  rw [hid]
  have h1 : 0 ≤ (v 0 - (1 / 10) * v 1 - (3 / 2) * v 2) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (199 / 100 : ℝ) * (v 1 - (65 / 199) * v 2) ^ 2 := by positivity
  have h3 : 0 ≤ (1500 / 199 : ℝ) * v 2 ^ 2 := by positivity
  have h3d_nn : 0 ≤ (10 : ℝ)⁻¹ ^ 10 * ((v 0 - (1 / 10) * v 1 - (3 / 2) * v 2) ^ 2 +
      (199 / 100) * (v 1 - (65 / 199) * v 2) ^ 2 + (1500 / 199) * v 2 ^ 2) := by positivity
  have hs3 : 0 ≤ G23⁻¹ * v 3 ^ 2 := by positivity
  have hs4 : 0 ≤ G31⁻¹ * v 4 ^ 2 := by positivity
  have hs5 : 0 ≤ G12⁻¹ * v 5 ^ 2 := by positivity
  by_contra hle
  push Not at hle
  have h3d_0 : (v 0 - (1 / 10) * v 1 - (3 / 2) * v 2) ^ 2 +
      (199 / 100) * (v 1 - (65 / 199) * v 2) ^ 2 + (1500 / 199) * v 2 ^ 2 = 0 := by
    have : (10 : ℝ)⁻¹ ^ 10 * ((v 0 - (1 / 10) * v 1 - (3 / 2) * v 2) ^ 2 +
        (199 / 100) * (v 1 - (65 / 199) * v 2) ^ 2 + (1500 / 199) * v 2 ^ 2) ≤ 0 := by linarith
    exact le_antisymm (nonpos_of_mul_nonpos_right this (by positivity)) (by linarith)
  have hv2 : v 2 = 0 := by
    have : (1500 / 199 : ℝ) * v 2 ^ 2 ≤ 0 := by linarith
    exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right this (by norm_num))
      (sq_nonneg _))
  have hv1 : v 1 = 0 := by
    have : (199 / 100 : ℝ) * (v 1 - (65 / 199) * v 2) ^ 2 ≤ 0 := by linarith
    have hsq0 : v 1 - (65 / 199) * v 2 = 0 :=
      sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right this (by norm_num)) (sq_nonneg _))
    linarith
  have hv0 : v 0 = 0 := by
    have : (v 0 - (1 / 10) * v 1 - (3 / 2) * v 2) ^ 2 ≤ 0 := by linarith
    have hsq0 : v 0 - (1 / 10) * v 1 - (3 / 2) * v 2 = 0 :=
      sq_eq_zero_iff.mp (le_antisymm this (sq_nonneg _))
    linarith
  have hv3 : v 3 = 0 := by
    have : G23⁻¹ * v 3 ^ 2 ≤ 0 := by linarith
    exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right this (inv_pos.mpr h23))
      (sq_nonneg _))
  have hv4 : v 4 = 0 := by
    have : G31⁻¹ * v 4 ^ 2 ≤ 0 := by linarith
    exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right this (inv_pos.mpr h31))
      (sq_nonneg _))
  have hv5 : v 5 = 0 := by
    have : G12⁻¹ * v 5 ^ 2 ≤ 0 := by linarith
    exact sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right this (inv_pos.mpr h12))
      (sq_nonneg _))
  apply hv; ext i; fin_cases i <;> assumption

/-- Section 6 orthotropic mean elasticity matrix `[C̲] = ([C̲]⁻¹)⁻¹`. -/
def section6ElasticityMatrix (G23 G31 G12 : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  (section6ComplianceMatrix G23 G31 G12)⁻¹

/-- Section 6 orthotropic mean elasticity matrix `[C̲] ∈ 𝕄₆⁺` packaged as `PosDefMatrix6`. -/
def section6MeanMatrix {G23 G31 G12 : ℝ} (h23 : 0 < G23) (h31 : 0 < G31) (h12 : 0 < G12) :
    PosDefMatrix6 :=
  let hpd := (posDef_section6ComplianceMatrix h23 h31 h12).inv
  ⟨⟨section6ElasticityMatrix G23 G31 G12, hpd.isHermitian⟩, hpd⟩

/-- Section 6 fluctuation hyperparameter `δ_c = 0.4`. -/
def section6DeltaC : ℝ := 0.4

/-- Section 6 half-grid parameter `ν̂_s = 4` (`ν_s = 8`, `ν = 512`, `ν̂ = 64`). -/
def section6NuHalf : ℕ := 4

theorem section6DeltaC_pos : 0 < section6DeltaC := by rw [section6DeltaC]; norm_num

theorem section6DeltaC_lt : section6DeltaC < √(7 / 11) := by
  rw [section6DeltaC, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 0.4)]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem section6DeltaUnc_lt_inv_sqrt_three {δ : ℝ} (h0 : 0 ≤ δ) (hδ : δ ≤ 0.4) :
    δ < 1 / √3 := by
  have hsq : δ ^ 2 < 1 / 3 := by nlinarith
  have hr : 1 / √3 = √(1 / 3) := by rw [one_div, one_div, Real.sqrt_inv]
  rw [hr, ← Real.sqrt_sq h0]
  exact Real.sqrt_lt_sqrt (sq_nonneg δ) hsq

/-- Lower correlation-length endpoint `w^{min} = L̲_c (1 - √3 δ_{L_c})` of Section 6(iii). -/
def wMinUniform (Lc δLc : ℝ) : ℝ := Lc * (1 - √3 * δLc)

/-- Upper correlation-length endpoint `w^{max} = 2 L̲_c - w^{min}` of Section 6(iii). -/
def wMaxUniform (Lc δLc : ℝ) : ℝ := 2 * Lc - wMinUniform Lc δLc

theorem wMinUniform_pos {Lc δLc : ℝ} (hLc : 0 < Lc) (hδ : δLc < 1 / √3) :
    0 < wMinUniform Lc δLc := by
  rw [wMinUniform]
  have h1 : √3 * δLc < 1 := by
    have hs : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
    simpa [mul_one_div, div_self hs.ne'] using mul_lt_mul_of_pos_left hδ hs
  exact mul_pos hLc (sub_pos.mpr h1)

theorem wMinUniform_lt_wMaxUniform {Lc δLc : ℝ} (hLc : 0 < Lc) (hδ : 0 < δLc) :
    wMinUniform Lc δLc < wMaxUniform Lc δLc := by
  rw [wMaxUniform, wMinUniform]
  have hs : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  nlinarith [mul_pos (mul_pos hLc hs) hδ]

/-- Mean value `E{W_j} = L̲_c` for `W_j ~ Uniform[w^{min}, w^{max}]` (Section 6(iii)). -/
theorem integral_id_uniformMeasure_section6 {Lc δLc : ℝ} (hLc : 0 < Lc) (hδ : 0 < δLc) :
    ∫ x, x ∂TauCeti.Probability.uniformMeasure (wMinUniform Lc δLc) (wMaxUniform Lc δLc) = Lc := by
  rw [TauCeti.Probability.integral_id_uniformMeasure (wMinUniform_lt_wMaxUniform hLc hδ),
    wMaxUniform]
  ring

/-- Exact variance identity `Var(W_j) = (L̲_c δ_{L_c})²` for `W_j ~ Uniform[w^{min}, w^{max}]`
(coefficient of variation `δ_{L_c}`, Section 6(iii)). -/
theorem variance_id_uniformMeasure_section6 {Lc δLc : ℝ} (hLc : 0 < Lc) (hδ : 0 < δLc) :
    variance id (TauCeti.Probability.uniformMeasure (wMinUniform Lc δLc) (wMaxUniform Lc δLc)) =
      (Lc * δLc) ^ 2 := by
  rw [TauCeti.Probability.variance_id_uniformMeasure (wMinUniform_lt_wMaxUniform hLc hδ),
    wMaxUniform, wMinUniform]
  have hdiff : 2 * Lc - Lc * (1 - √3 * δLc) - Lc * (1 - √3 * δLc) = 2 * √3 * Lc * δLc := by
    ring
  rw [hdiff, mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

/-- Normalized largest eigenvalue `Λ₁ = Λ̃₁ / E{Λ̃₁}` (normalized effective operator norm,
Section 6(vi)–(vii)). -/
def normalizedLargestEigenvalue {Θ : Type*} [MeasurableSpace Θ] (P : Measure Θ)
    (Λ₁ : Θ → ℝ) (ω : Θ) : ℝ :=
  Λ₁ ω / ∫ ω', Λ₁ ω' ∂P

theorem normalizedLargestEigenvalue_def {Θ : Type*} [MeasurableSpace Θ] (P : Measure Θ)
    (Λ₁ : Θ → ℝ) (ω : Θ) :
    normalizedLargestEigenvalue P Λ₁ ω = Λ₁ ω / ∫ ω', Λ₁ ω' ∂P := by
  unfold normalizedLargestEigenvalue; rfl

/-- Unit expectation `E{Λ₁} = 1` of the normalized largest eigenvalue when `Λ̃₁ ∈ L¹(P)` and
`E{Λ̃₁} ≠ 0`. -/
theorem integral_normalizedLargestEigenvalue {Θ : Type*} [MeasurableSpace Θ] (P : Measure Θ)
    {Λ₁ : Θ → ℝ} (hmean : ∫ ω', Λ₁ ω' ∂P ≠ 0) :
    ∫ ω, normalizedLargestEigenvalue P Λ₁ ω ∂P = 1 := by
  simp_rw [normalizedLargestEigenvalue_def, div_eq_mul_inv]
  rw [integral_mul_const, mul_inv_cancel₀ hmean]

/-- Scale-separation exceedance probability `P(η) = Prob{1 - η < Λ₁ ≤ 1 + η}`
(`\label{eq:eq73}`, Section 6(vii)). -/
def rveExceedanceProb {Θ : Type*} [MeasurableSpace Θ] (P : Measure Θ) (Λ₁ : Θ → ℝ)
    (η : ℝ) : ℝ :=
  P.real (normalizedLargestEigenvalue P Λ₁ ⁻¹' Set.Ioc (1 - η) (1 + η))

theorem rveExceedanceProb_def {Θ : Type*} [MeasurableSpace Θ] (P : Measure Θ) (Λ₁ : Θ → ℝ)
    (η : ℝ) :
    rveExceedanceProb P Λ₁ η =
      P.real (normalizedLargestEigenvalue P Λ₁ ⁻¹' Set.Ioc (1 - η) (1 + η)) := by
  unfold rveExceedanceProb; rfl

/-- Boundedness `P(η) ∈ [0, 1]` for every `η ∈ ℝ`. -/
theorem rveExceedanceProb_mem_Icc {Θ : Type*} [MeasurableSpace Θ] (P : Measure Θ)
    [IsProbabilityMeasure P] (Λ₁ : Θ → ℝ) (η : ℝ) :
    rveExceedanceProb P Λ₁ η ∈ Icc (0 : ℝ) 1 :=
  ⟨measureReal_nonneg, measureReal_le_one⟩

/-- Monotonicity `η₁ ≤ η₂ → P(η₁) ≤ P(η₂)` of the RVE probability function on `(0, ∞)`. -/
theorem monotoneOn_rveExceedanceProb {Θ : Type*} [MeasurableSpace Θ] (P : Measure Θ)
    [IsFiniteMeasure P] (Λ₁ : Θ → ℝ) : MonotoneOn (rveExceedanceProb P Λ₁) (Ioi 0) := by
  intro η₁ _ η₂ _ hle
  rw [rveExceedanceProb_def, rveExceedanceProb_def]
  exact measureReal_mono (Set.preimage_mono (Set.Ioc_subset_Ioc (by linarith) (by linarith)))

/-- Exact cumulative-distribution-function difference formula (`\label{eq:eq73}`,
`manuscriptArXiv.tex:1242`): `P(η) = F_{Λ₁}(1 + η) - F_{Λ₁}(1 - η)` for all `η ≥ 0`. -/
theorem rveExceedanceProb_eq_cdf_sub {Θ : Type*} [MeasurableSpace Θ] (P : Measure Θ)
    [IsProbabilityMeasure P] {Λ₁ : Θ → ℝ} (hMeas : AEMeasurable Λ₁ P) {η : ℝ} (hη : 0 ≤ η) :
    rveExceedanceProb P Λ₁ η =
      cdf (P.map (normalizedLargestEigenvalue P Λ₁)) (1 + η) -
        cdf (P.map (normalizedLargestEigenvalue P Λ₁)) (1 - η) := by
  have hN_meas : AEMeasurable (normalizedLargestEigenvalue P Λ₁) P :=
    hMeas.div_const _
  have : IsProbabilityMeasure (P.map (normalizedLargestEigenvalue P Λ₁)) :=
    (Measure.isProbabilityMeasure_map_iff hN_meas).mpr inferInstance
  rw [rveExceedanceProb_def, Measure.real_def,
    ← Measure.map_apply_of_aemeasurable hN_meas measurableSet_Ioc,
    ← Measure.real_def, Measure.measureReal_Ioc_eq_cdf_sub _ (by linarith)]

/-! ### 4. Joint Intended-Domain Witness (Proposition 4 through Section 6) -/

/-- Concrete intended-domain product probability space, separable Section 6 orthotropic model,
parameterized random-spectrum laws (`W_j ~ U[w_min, w_max]`, `Y_{jb} ~ U[0, 1]`, `Ψ ~ U[0, 1]`,
`Φ ~ U[0, 2π]`, joint `iIndepFun` of `(W, Y, Ψ, Φ)`, `S_rv ⟂ᵢ[P] Ξ`, `AEMeasurable S_rv P`),
almost-sure support `S_rv ∈ paramSpaceS` and positive separable denominator sum, Corollary 2
`L²(P)` eigenvalues `Λ̃` with Rayleigh lower bound `0 < c̲_ε ≤ E{Λ̃₁}` and moment inequality, and
Section 6 RVE CDF difference identity `Eq. (73)` inhabited jointly on `Ω = (0, 1)³`. -/
theorem exists_section6_intended_domain_witness :
    ∃ (Θ : Type) (_ : MeasurableSpace Θ) (P : Measure Θ) (_ : IsProbabilityMeasure P)
      (S_rv : Θ → SpectrumParam section6NuHalf)
      (Ψ Φ : TauCeti.upperTriangle 6 → SpectralGrid section6NuHalf → Θ → ℝ)
      (c₀ : ℝ),
      let Ω := section6Domain;
      let C₀ := section6MeanMatrix (G23 := 10 ^ 9) (G31 := 10 ^ 9) (G12 := 10 ^ 9)
        (by positivity) (by positivity) (by positivity);
      let δVec : Fin 3 → ℝ := fun _ ↦ (0.4 : ℝ);
      let q := separableModFactor δVec;
      let wMin : Fin 3 → ℝ := fun _ ↦ wMinUniform 0.2 0.4;
      let wMax : Fin 3 → ℝ := fun _ ↦ wMaxUniform 0.2 0.4;
      let Λunc := uncertainEffectiveEigenvalues Ω isBounded_section6Domain nonempty_section6Domain
        C₀ zero_lt_one section6DeltaC_pos section6DeltaC_lt unitTriangularDensity q S_rv Ψ Φ;
      let ΛuncVec : Θ → VoigtVec := fun ω ↦ WithLp.toLp 2 (Λunc ω);
      0 < c₀ ∧
        (∀ v : VoigtVec,
          c₀ * ‖v‖ ^ 2 ≤ ⟪((C₀.1 : Matrix (Fin 6) (Fin 6) ℝ)).toEuclideanLin v, v⟫_ℝ) ∧
        AEMeasurable S_rv P ∧
        (∀ j : Fin 3, pdf.IsUniform (fun ω ↦ (S_rv ω).1 j) (Icc (wMin j) (wMax j)) P) ∧
        (∀ (j : Fin 3) (b : Fin section6NuHalf),
          pdf.IsUniform (fun ω ↦ (S_rv ω).2 j b) (Icc (0 : ℝ) 1) P) ∧
        (∀ mn β, pdf.IsUniform (Ψ mn β) (Icc (0 : ℝ) 1) P) ∧
        (∀ mn β, pdf.IsUniform (Φ mn β) (Icc (0 : ℝ) (2 * Real.pi)) P) ∧
        iIndepFun (Sum.elim (Sum.elim (fun j ω ↦ (S_rv ω).1 j)
          (fun p : Fin 3 × Fin section6NuHalf ↦ fun ω ↦ (S_rv ω).2 p.1 p.2))
          (xiGermFamily Ψ Φ)) P ∧
        S_rv ⟂ᵢ[P] xiRandomVec Ψ Φ ∧
        iIndepFun (xiGermFamily Ψ Φ) P ∧
        (∀ᵐ ω ∂P, S_rv ω ∈ paramSpaceS section6NuHalf wMin wMax) ∧
        (∀ y ∈ paramSpaceY section6NuHalf,
          0 < ∑ β' : SpectralGrid section6NuHalf,
            fullAmplitude unitTriangularDensity q y β' ^ 2) ∧
        MemLp ΛuncVec 2 P ∧
        (∀ a b : Fin 6, MemLp (fun ω ↦ uncertainEffectiveMatrix Ω isBounded_section6Domain C₀
          zero_lt_one section6DeltaC_pos section6DeltaC_lt
          unitTriangularDensity q S_rv Ψ Φ ω a b) 2 P) ∧
        ∫ ω, ‖ΛuncVec ω‖ ^ 2 ∂P ≤
          168 * (coercivityConst c₀ 1 ^ 2)⁻¹ *
            ∫ ω, gammaBoundElasticityRV C₀ 1 section6DeltaC Ψ Φ ω ^ 4 ∂P +
          2 * ∫ ω, gammaBoundElasticityRV C₀ 1 section6DeltaC Ψ Φ ω ^ 2 ∂P ∧
        Integrable (fun ω ↦ Λunc ω 0) P ∧
        0 < coercivityConst c₀ 1 ∧
        coercivityConst c₀ 1 ≤ ∫ ω, Λunc ω 0 ∂P ∧
        0 < ∫ ω, Λunc ω 0 ∂P ∧
        Integrable (fun ω ↦ ∑ k : Fin 6, Λunc ω k ^ 2) P ∧
        (∀ η ∈ Ioc (0 : ℝ) 1,
          rveExceedanceProb P (fun ω ↦ Λunc ω 0) η =
            cdf (P.map (normalizedLargestEigenvalue P (fun ω ↦ Λunc ω 0))) (1 + η) -
              cdf (P.map (normalizedLargestEigenvalue P (fun ω ↦ Λunc ω 0))) (1 - η)) := by
  let Idx :=
    (Fin 3 ⊕ (Fin 3 × Fin section6NuHalf)) ⊕
      (TauCeti.upperTriangle 6 × (SpectralGrid section6NuHalf ⊕ SpectralGrid section6NuHalf))
  let Θ := Idx → ℝ
  let wMin : Fin 3 → ℝ := fun _ ↦ wMinUniform 0.2 0.4
  let wMax : Fin 3 → ℝ := fun _ ↦ wMaxUniform 0.2 0.4
  let μ : Idx → Measure ℝ := fun i ↦ match i with
    | Sum.inl (Sum.inl j) => TauCeti.Probability.uniformMeasure (wMin j) (wMax j)
    | Sum.inl (Sum.inr _) => TauCeti.Probability.uniformMeasure 0 1
    | Sum.inr (_, Sum.inl _) => TauCeti.Probability.uniformMeasure 0 1
    | Sum.inr (_, Sum.inr _) => TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)
  have hprob : ∀ i : Idx, IsProbabilityMeasure (μ i) := by
    rintro ((j | _) | ⟨_, _ | _⟩)
    · exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure
        (wMinUniform_lt_wMaxUniform (by norm_num) (by norm_num))
    · exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
    · exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure zero_lt_one
    · exact TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by positivity)
  let P : Measure Θ := Measure.pi μ
  let W_rv : Θ → Space3 := fun ω ↦ WithLp.toLp 2 fun j : Fin 3 ↦ ω (Sum.inl (Sum.inl j))
  let Y_rv : Θ → Matrix (Fin 3) (Fin section6NuHalf) ℝ :=
    fun ω ↦ Matrix.of fun j b ↦ ω (Sum.inl (Sum.inr (j, b)))
  let S_rv : Θ → SpectrumParam section6NuHalf := fun ω ↦ (W_rv ω, Y_rv ω)
  let Ψ : TauCeti.upperTriangle 6 → SpectralGrid section6NuHalf → Θ → ℝ :=
    fun mn β ω ↦ ω (Sum.inr (mn, Sum.inl β))
  let Φ : TauCeti.upperTriangle 6 → SpectralGrid section6NuHalf → Θ → ℝ :=
    fun mn β ω ↦ ω (Sum.inr (mn, Sum.inr β))
  let Ω := section6Domain
  let C₀ := section6MeanMatrix (G23 := 10 ^ 9) (G31 := 10 ^ 9) (G12 := 10 ^ 9)
    (by positivity) (by positivity) (by positivity)
  let δVec : Fin 3 → ℝ := fun _ ↦ (0.4 : ℝ)
  let q := separableModFactor (νh := section6NuHalf) δVec
  have hPi_indep : iIndepFun (fun i (ω : Θ) ↦ ω i) P :=
    iIndepFun_pi fun _ ↦ measurable_id.aemeasurable
  have hAll_indep :
      iIndepFun (Sum.elim (Sum.elim (fun j ω ↦ (S_rv ω).1 j)
        (fun p : Fin 3 × Fin section6NuHalf ↦ fun ω ↦ (S_rv ω).2 p.1 p.2))
        (xiGermFamily Ψ Φ)) P := by
    have heq : Sum.elim (Sum.elim (fun j ω ↦ (S_rv ω).1 j)
        (fun p : Fin 3 × Fin section6NuHalf ↦ fun ω ↦ (S_rv ω).2 p.1 p.2))
        (xiGermFamily Ψ Φ) = fun i (ω : Θ) ↦ ω i := by
      ext i ω
      rcases i with (j | ⟨j, b⟩) | ⟨mn, β | β⟩
      · rfl
      · rfl
      · exact xiGermFamily_inl Ψ Φ mn β ω
      · exact xiGermFamily_inr Ψ Φ mn β ω
    rw [heq]
    exact hPi_indep
  have hS_indep_xi : S_rv ⟂ᵢ[P] xiRandomVec Ψ Φ := by
    have hdisj : Disjoint
        (Set.range (Sum.inl : Fin 3 ⊕ (Fin 3 × Fin section6NuHalf) → Idx))
        (Set.range (Sum.inr :
          TauCeti.upperTriangle 6 × (SpectralGrid section6NuHalf ⊕ SpectralGrid section6NuHalf) →
            Idx)) := by
      rw [Set.disjoint_iff]
      rintro _ ⟨⟨_, rfl⟩, ⟨_, h⟩⟩
      cases h
    have hset := hPi_indep.indepFun_set _ _ hdisj fun i ↦ measurable_pi_apply i
    let gS : (Set.range (Sum.inl : Fin 3 ⊕ (Fin 3 × Fin section6NuHalf) → Idx) → ℝ) →
        SpectrumParam section6NuHalf := fun u ↦
      (WithLp.toLp 2 fun j : Fin 3 ↦ u ⟨Sum.inl (Sum.inl j), ⟨_, rfl⟩⟩,
        Matrix.of fun j b ↦ u ⟨Sum.inl (Sum.inr (j, b)), ⟨_, rfl⟩⟩)
    let gXi : (Set.range (Sum.inr :
        TauCeti.upperTriangle 6 × (SpectralGrid section6NuHalf ⊕ SpectralGrid section6NuHalf) →
          Idx) → ℝ) → XiCoord section6NuHalf := fun v ↦
      (fun mn β ↦ rayleighAmplitude (v ⟨Sum.inr (mn, Sum.inl β), ⟨_, rfl⟩⟩),
        fun mn β ↦ v ⟨Sum.inr (mn, Sum.inr β), ⟨_, rfl⟩⟩)
    have hgS : Measurable gS := by
      refine Measurable.prodMk ?_ ?_
      · exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.measurable.comp
          (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _)
      · exact (by fun_prop : Continuous (Matrix.of :
          (Fin 3 → Fin section6NuHalf → ℝ) → Matrix (Fin 3) (Fin section6NuHalf) ℝ)).measurable.comp
          (measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _)
    have hRay_meas : Measurable rayleighAmplitude :=
      (funext rayleighAmplitude_apply).symm ▸ (measurable_neg.comp Real.measurable_log).sqrt
    have hgXi : Measurable gXi := by
      refine Measurable.prodMk ?_ ?_
      · refine measurable_pi_iff.mpr fun mn ↦ measurable_pi_iff.mpr fun β ↦ ?_
        exact hRay_meas.comp (measurable_pi_apply _)
      · exact measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
    have hS_eq : S_rv = gS ∘ fun (ω : Θ) (i : Set.range (Sum.inl :
        Fin 3 ⊕ (Fin 3 × Fin section6NuHalf) → Idx)) ↦ ω i.1 := by
      funext ω; rfl
    have hXi_eq : xiRandomVec Ψ Φ = gXi ∘ fun (ω : Θ) (i : Set.range (Sum.inr :
        TauCeti.upperTriangle 6 × (SpectralGrid section6NuHalf ⊕ SpectralGrid section6NuHalf) →
          Idx)) ↦ ω i.1 := by
      funext ω
      rw [xiRandomVec_def]
      rfl
    rw [hS_eq, hXi_eq]
    exact hset.comp hgS hgXi
  have hGerm_indep : iIndepFun (xiGermFamily Ψ Φ) P := by
    have heq : xiGermFamily Ψ Φ = fun p (ω : Θ) ↦ ω (Sum.inr p) := by
      ext ⟨mn, β | β⟩ ω
      · rw [xiGermFamily_inl]
      · rw [xiGermFamily_inr]
    rw [heq]
    exact hPi_indep.precomp Sum.inr_injective
  have hEval_law : ∀ i : Idx, HasLaw (fun ω : Θ ↦ ω i) (μ i) P := fun i ↦
    ⟨(measurable_pi_apply i).aemeasurable, by simpa [P] using Measure.pi_map_eval μ i⟩
  have hW_unif : ∀ j : Fin 3, pdf.IsUniform (fun ω ↦ (S_rv ω).1 j) (Icc (wMin j) (wMax j)) P :=
    fun j ↦ isUniform_Icc_iff_hasLaw_uniformMeasure.mpr (hEval_law (Sum.inl (Sum.inl j)))
  have hW_mem : ∀ᵐ ω ∂P, W_rv ω ∈ paramSpaceW wMin wMax := by
    rw [show (∀ᵐ ω ∂P, W_rv ω ∈ paramSpaceW wMin wMax) ↔
        ∀ᵐ ω ∂P, ∀ j : Fin 3, W_rv ω j ∈ Icc (wMin j) (wMax j) by
      simp_rw [mem_paramSpaceW_iff]]
    refine ae_all_iff.mpr fun j ↦ ?_
    have hLaw := hEval_law (Sum.inl (Sum.inl j))
    have hae_Ioc : ∀ᵐ x ∂μ (Sum.inl (Sum.inl j)), x ∈ Ioc (wMin j) (wMax j) :=
      TauCeti.Probability.ae_mem_Ioc_uniformMeasure
    have hae_X : ∀ᵐ ω ∂P, W_rv ω j ∈ Ioc (wMin j) (wMax j) :=
      (ae_map_iff hLaw.aemeasurable measurableSet_Ioc).mp (hLaw.map_eq.symm ▸ hae_Ioc)
    filter_upwards [hae_X] with ω hω using Ioc_subset_Icc_self hω
  have hY_unif : ∀ j b, pdf.IsUniform (fun ω ↦ Y_rv ω j b) (Icc (0 : ℝ) 1) P := fun j b ↦
    isUniform_Icc_iff_hasLaw_uniformMeasure.mpr (hEval_law (Sum.inl (Sum.inr (j, b))))
  have hΨ : ∀ mn β, pdf.IsUniform (Ψ mn β) (Icc (0 : ℝ) 1) P := fun mn β ↦
    isUniform_Icc_iff_hasLaw_uniformMeasure.mpr (hEval_law (Sum.inr (mn, Sum.inl β)))
  have hΦ : ∀ mn β, pdf.IsUniform (Φ mn β) (Icc (0 : ℝ) (2 * Real.pi)) P := fun mn β ↦
    isUniform_Icc_iff_hasLaw_uniformMeasure.mpr (hEval_law (Sum.inr (mn, Sum.inr β)))
  have hS_mem : ∀ᵐ ω ∂P, S_rv ω ∈ paramSpaceS section6NuHalf wMin wMax := by
    filter_upwards [hW_mem, ae_mem_paramSpaceY hY_unif] with ω hW hY
    exact (mem_paramSpaceS_iff _ _ _ _).mpr ⟨hW, hY⟩
  have hS_meas : AEMeasurable S_rv P := by
    refine AEMeasurable.prodMk ?_ ?_
    · exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.measurable.comp
        (measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _)).aemeasurable
    · exact ((by fun_prop : Continuous (Matrix.of :
        (Fin 3 → Fin section6NuHalf → ℝ) → Matrix (Fin 3) (Fin section6NuHalf) ℝ)).measurable.comp
        (measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦
          measurable_pi_apply _)).aemeasurable
  have hAmpY : ∀ y ∈ paramSpaceY section6NuHalf,
      0 < ∑ β' : SpectralGrid section6NuHalf,
        fullAmplitude unitTriangularDensity q y β' ^ 2 := fun y hy ↦ by
    refine sum_fullAmplitude_separable_sq_pos (by rw [section6NuHalf]; norm_num) (fun j ↦ ?_) hy
    have hlt := section6DeltaUnc_lt_inv_sqrt_three (δ := (0.4 : ℝ)) (by norm_num) le_rfl
    simpa [δVec, abs_of_pos (by norm_num : (0 : ℝ) < 0.4)] using hlt
  have hwMin : ∀ j : Fin 3, 0 < wMin j := fun _ ↦
    wMinUniform_pos (by norm_num) (section6DeltaUnc_lt_inv_sqrt_three (by norm_num) le_rfl)
  have hq : ∀ βh, ContinuousOn (q βh) (paramSpaceY section6NuHalf) :=
    fun βh ↦ continuousOn_separableModFactor δVec βh
  obtain ⟨c₀, hc₀, hC₀⟩ := exists_rayleigh_lower_bound_posDefMatrix6 C₀
  have hcor2 := corollary2_uncertainEffectiveEigenvalues Ω isBounded_section6Domain
    nonempty_section6Domain C₀ hc₀ hC₀ zero_lt_one section6DeltaC_pos section6DeltaC_lt
    unitTriangularDensity hq hAmpY hwMin hS_meas hS_mem hΨ hΦ
  rcases hcor2 with ⟨hΛ_lp, hM_lp, _, hMoment, _, hΛ0_int, hcε_pos, hΛ0_ge⟩
  have hIntSq_eq : ∀ ω, ‖WithLp.toLp 2 (uncertainEffectiveEigenvalues Ω isBounded_section6Domain
      nonempty_section6Domain C₀ zero_lt_one section6DeltaC_pos section6DeltaC_lt
      unitTriangularDensity q S_rv Ψ Φ ω)‖ ^ 2 = ∑ k : Fin 6,
      uncertainEffectiveEigenvalues Ω isBounded_section6Domain nonempty_section6Domain C₀
        zero_lt_one section6DeltaC_pos section6DeltaC_lt unitTriangularDensity q S_rv Ψ Φ
        ω k ^ 2 := fun ω ↦ by
    rw [PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hIntSq : Integrable (fun ω ↦ ∑ k : Fin 6,
      uncertainEffectiveEigenvalues Ω isBounded_section6Domain nonempty_section6Domain C₀
        zero_lt_one section6DeltaC_pos section6DeltaC_lt unitTriangularDensity q S_rv Ψ Φ
        ω k ^ 2) P :=
    hΛ_lp.norm.integrable_sq.congr (Eventually.of_forall hIntSq_eq)
  refine ⟨Θ, inferInstance, P, inferInstance, S_rv, Ψ, Φ, c₀,
    hc₀, hC₀, hS_meas, hW_unif, hY_unif, hΨ, hΦ, hAll_indep, hS_indep_xi, hGerm_indep,
    hS_mem, hAmpY, hΛ_lp, hM_lp, hMoment, hΛ0_int, hcε_pos, hΛ0_ge,
    lt_of_lt_of_le hcε_pos hΛ0_ge, hIntSq, fun η hη ↦ ?_⟩
  exact rveExceedanceProb_eq_cdf_sub P hΛ0_int.aemeasurable hη.1.le

end Papers.arxiv_2106_07706

end
