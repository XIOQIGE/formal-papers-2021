module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sissi Xiaoxiao Wu, Sherry Xue-Ying Ni,
   Jiaying Li, Anthony Man-Cho So, "Quartic Perturbation-based Outage-constrained Robust Design
   in Two-hop One-way Relay Networks", arXiv:2101.06907 (v1), https://arxiv.org/abs/2101.06907.
   Original paper copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2101_06907.SystemModel
public import TauCeti.Analysis.Complex.Euclidean.Space

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine

/-!
# Realification of Complex Channel Perturbations and Complex Gaussian Moments

Realification equivalence between `(Fin L → ℂ) × (Fin L → ℂ)` under `channelPerturbMeasure L` and
the isotropic standard real Gaussian vector `ξ = √2 (Re x, Im x, Re y, Im y) ~ N(0, I_{4L})` on
`EuclideanSpace ℝ ((Fin L ⊕ Fin L) ⊕ (Fin L ⊕ Fin L))`, together with exact complex Gaussian
moments up to degree 4 used in Sections III–IV of `arXiv:2101.06907v1`.

## Main declarations

* `Papers.«arxiv-2101.06907».PerturbIdx`,
  `Papers.«arxiv-2101.06907».complexVecToReal`,
  `Papers.«arxiv-2101.06907».perturbToReal`,
  `Papers.«arxiv-2101.06907».map_complexVecToReal_stdComplexGaussian`,
  `Papers.«arxiv-2101.06907».map_perturbToReal_channelPerturbMeasure`,
  `Papers.«arxiv-2101.06907».hasLaw_perturbToReal`.
* Complex Gaussian moments for `stdComplexGaussian L`:
  `Papers.«arxiv-2101.06907».iIndepFun_eval_stdComplexGaussian`,
  `Papers.«arxiv-2101.06907».integral_prod_eval_stdComplexGaussian`,
  `Papers.«arxiv-2101.06907».integral_pow_mul_conj_pow_eq_zero_stdComplexGaussian`,
  `Papers.«arxiv-2101.06907».integral_normSq_stdComplexGaussian`,
  `Papers.«arxiv-2101.06907».integral_normSq_sq_stdComplexGaussian`,
  `Papers.«arxiv-2101.06907».integral_normSq_sub_one_sq_stdComplexGaussian`.

## Source correspondence

* `Outage_Constrained_BF.tex` (`\label{sec:3}`, `\label{sec:4}`,
  `Tab. I`, `Tab. II`).
-/

public section

noncomputable section

namespace Papers.arxiv_2101_06907

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ComplexOrder ENNReal MatrixOrder NNReal

/-! ### Realification of complex Gaussian perturbations -/

/-- Index type `(Fin L ⊕ Fin L) ⊕ (Fin L ⊕ Fin L)` of cardinality `4 * L` for the realification
`ξ = √2 (Re x, Im x, Re y, Im y)` of `(x, y) ∈ (Fin L → ℂ) × (Fin L → ℂ)`. -/
abbrev PerturbIdx (L : ℕ) : Type := (Fin L ⊕ Fin L) ⊕ (Fin L ⊕ Fin L)

private noncomputable def sqrtTwoComplexRealEquiv (L : ℕ) :
    (Fin L → ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin L ⊕ Fin L) :=
  let hsq : √2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  let e : (Fin L → ℂ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin L ⊕ Fin L) :=
    { toFun := fun z ↦ √2 • TauCeti.complexToRealEuclidean (Fin L) z
      invFun := fun x ↦ (TauCeti.complexToRealEuclidean (Fin L)).symm ((√2)⁻¹ • x)
      left_inv := fun z ↦ by
        dsimp only
        rw [smul_smul, inv_mul_cancel₀ hsq, one_smul]
        exact (TauCeti.complexToRealEuclidean (Fin L)).left_inv z
      right_inv := fun x ↦ by
        dsimp only
        simp [smul_smul]
      map_add' := fun z w ↦ by simp [smul_add]
      map_smul' := fun r z ↦ by simp [smul_comm r (√2)] }
  LinearEquiv.toContinuousLinearEquiv e

/-- Real continuous linear equivalence `z ↦ √2 (Re z, Im z)` mapping `Fin L → ℂ` to
`EuclideanSpace ℝ (Fin L ⊕ Fin L)`. -/
def complexVecToReal (L : ℕ) : (Fin L → ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin L ⊕ Fin L) :=
  sqrtTwoComplexRealEquiv L

@[simp]
theorem complexVecToReal_apply_inl (L : ℕ) (z : Fin L → ℂ) (i : Fin L) :
    complexVecToReal L z (Sum.inl i) = √2 * (z i).re := by
  change (√2 • TauCeti.complexToRealEuclidean (Fin L) z) (Sum.inl i) = √2 * (z i).re
  simp

@[simp]
theorem complexVecToReal_apply_inr (L : ℕ) (z : Fin L → ℂ) (i : Fin L) :
    complexVecToReal L z (Sum.inr i) = √2 * (z i).im := by
  change (√2 • TauCeti.complexToRealEuclidean (Fin L) z) (Sum.inr i) = √2 * (z i).im
  simp

@[simp]
theorem complexVecToReal_symm_apply (L : ℕ) (x : EuclideanSpace ℝ (Fin L ⊕ Fin L)) (i : Fin L) :
    (complexVecToReal L).symm x i =
      ((x (Sum.inl i) : ℂ) + (x (Sum.inr i) : ℂ) * Complex.I) / (√2 : ℂ) := by
  change (TauCeti.complexToRealEuclidean (Fin L)).symm ((√2)⁻¹ • x) i = _
  rw [TauCeti.complexToRealEuclidean_symm_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_inv]
  ring

/-- Combined realification equivalence `(x, y) ↦ √2 (Re x, Im x, Re y, Im y)` from
`(Fin L → ℂ) × (Fin L → ℂ)` to `EuclideanSpace ℝ (PerturbIdx L)`. -/
def perturbToReal (L : ℕ) :
    ((Fin L → ℂ) × (Fin L → ℂ)) ≃L[ℝ] EuclideanSpace ℝ (PerturbIdx L) :=
  ((complexVecToReal L).prodCongr (complexVecToReal L)).trans
    (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin L ⊕ Fin L) (κ := Fin L ⊕ Fin L)).symm

@[simp]
theorem perturbToReal_apply_inl_inl (L : ℕ) (p : (Fin L → ℂ) × (Fin L → ℂ)) (i : Fin L) :
    perturbToReal L p (Sum.inl (Sum.inl i)) = √2 * (p.1 i).re := by
  simp [perturbToReal]

@[simp]
theorem perturbToReal_apply_inl_inr (L : ℕ) (p : (Fin L → ℂ) × (Fin L → ℂ)) (i : Fin L) :
    perturbToReal L p (Sum.inl (Sum.inr i)) = √2 * (p.1 i).im := by
  simp [perturbToReal]

@[simp]
theorem perturbToReal_apply_inr_inl (L : ℕ) (p : (Fin L → ℂ) × (Fin L → ℂ)) (i : Fin L) :
    perturbToReal L p (Sum.inr (Sum.inl i)) = √2 * (p.2 i).re := by
  simp [perturbToReal]

@[simp]
theorem perturbToReal_apply_inr_inr (L : ℕ) (p : (Fin L → ℂ) × (Fin L → ℂ)) (i : Fin L) :
    perturbToReal L p (Sum.inr (Sum.inr i)) = √2 * (p.2 i).im := by
  simp [perturbToReal]

@[simp]
theorem perturbToReal_symm_fst_apply (L : ℕ) (ξ : EuclideanSpace ℝ (PerturbIdx L)) (i : Fin L) :
    ((perturbToReal L).symm ξ).1 i =
      ((ξ (Sum.inl (Sum.inl i)) : ℂ) + (ξ (Sum.inl (Sum.inr i)) : ℂ) * Complex.I) / (√2 : ℂ) := by
  simp [perturbToReal]

@[simp]
theorem perturbToReal_symm_snd_apply (L : ℕ) (ξ : EuclideanSpace ℝ (PerturbIdx L)) (i : Fin L) :
    ((perturbToReal L).symm ξ).2 i =
      ((ξ (Sum.inr (Sum.inl i)) : ℂ) + (ξ (Sum.inr (Sum.inr i)) : ℂ) * Complex.I) / (√2 : ℂ) := by
  simp [perturbToReal]

/-- Pushing forward `stdComplexGaussian L` along `complexVecToReal L` yields `stdGaussian`. -/
theorem map_complexVecToReal_stdComplexGaussian (L : ℕ) :
    (stdComplexGaussian L).map (complexVecToReal L) =
      stdGaussian (EuclideanSpace ℝ (Fin L ⊕ Fin L)) := by
  have hcomp : (complexVecToReal L : (Fin L → ℂ) → EuclideanSpace ℝ (Fin L ⊕ Fin L)) =
      (fun v ↦ (0 : EuclideanSpace ℝ (Fin L ⊕ Fin L)) + √2 • v) ∘
        TauCeti.complexToRealEuclidean (Fin L) := by
    ext z k
    cases k <;> simp
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), stdComplexGaussian_def,
    TauCeti.Probability.map_complexToRealEuclidean_properComplexGaussianMeasure]
  have hcov : TauCeti.Probability.complexGaussianRealCovariance (1 : Matrix (Fin L) (Fin L) ℂ) =
      (2⁻¹ : ℝ) • (1 : Matrix (Fin L ⊕ Fin L) (Fin L ⊕ Fin L) ℝ) := by
    rw [TauCeti.Probability.complexGaussianRealCovariance_def, Matrix.realify_one]
  have hpsd : (TauCeti.Probability.complexGaussianRealCovariance
      (1 : Matrix (Fin L) (Fin L) ℂ)).PosSemidef :=
    (TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff _).mpr
      (Matrix.PosSemidef.one : (1 : Matrix (Fin L) (Fin L) ℂ).PosSemidef)
  rw [TauCeti.Probability.map_add_smul_multivariateGaussian _ hpsd _ (√2)]
  have hsmul : (√2 : ℝ) ^ 2 •
      TauCeti.Probability.complexGaussianRealCovariance (1 : Matrix (Fin L) (Fin L) ℂ) = 1 := by
    rw [hcov, smul_smul, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [zero_add, map_zero, smul_zero, hsmul, multivariateGaussian_zero_one]

/-- `complexVecToReal L` has standard real Gaussian law under `stdComplexGaussian L`. -/
theorem hasLaw_complexVecToReal_stdComplexGaussian (L : ℕ) :
    HasLaw (complexVecToReal L) (stdGaussian (EuclideanSpace ℝ (Fin L ⊕ Fin L)))
      (stdComplexGaussian L) :=
  ⟨(complexVecToReal L).continuous.aemeasurable, map_complexVecToReal_stdComplexGaussian L⟩

/-- Pushing forward `channelPerturbMeasure L` along `perturbToReal L` yields
`stdGaussian (EuclideanSpace ℝ (PerturbIdx L))`. -/
theorem map_perturbToReal_channelPerturbMeasure (L : ℕ) :
    (channelPerturbMeasure L).map (perturbToReal L) =
      stdGaussian (EuclideanSpace ℝ (PerturbIdx L)) := by
  let e1 : (Fin L → ℂ) → EuclideanSpace ℝ (Fin L ⊕ Fin L) := complexVecToReal L
  let e2CLM : (EuclideanSpace ℝ (Fin L ⊕ Fin L) × EuclideanSpace ℝ (Fin L ⊕ Fin L)) →L[ℝ]
      EuclideanSpace ℝ (PerturbIdx L) :=
    (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin L ⊕ Fin L) (κ := Fin L ⊕ Fin L)).symm
  have hcomp : (perturbToReal L : ((Fin L → ℂ) × (Fin L → ℂ)) → EuclideanSpace ℝ (PerturbIdx L)) =
      e2CLM ∘ Prod.map e1 e1 := rfl
  rw [hcomp, ← Measure.map_map e2CLM.continuous.measurable
      ((by fun_prop) : Measurable (Prod.map e1 e1)),
    channelPerturbMeasure_def, ← Measure.map_prod_map (stdComplexGaussian L) (stdComplexGaussian L)
      (by fun_prop) (by fun_prop),
    show Measure.map e1 (stdComplexGaussian L) =
      stdGaussian (EuclideanSpace ℝ (Fin L ⊕ Fin L)) from
      map_complexVecToReal_stdComplexGaussian L]
  refine Measure.ext_of_charFun ?_
  ext t
  rw [charFun_stdGaussian, charFun_apply,
    integral_map e2CLM.continuous.aemeasurable (by fun_prop)]
  let φ : EuclideanSpace ℝ (PerturbIdx L) →
      EuclideanSpace ℝ (Fin L ⊕ Fin L) × EuclideanSpace ℝ (Fin L ⊕ Fin L) :=
    EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin L ⊕ Fin L) (κ := Fin L ⊕ Fin L)
  have hinner : ∀ p : EuclideanSpace ℝ (Fin L ⊕ Fin L) × EuclideanSpace ℝ (Fin L ⊕ Fin L),
      inner ℝ (e2CLM p) t = inner ℝ p.1 (φ t).1 + inner ℝ p.2 (φ t).2 := fun p ↦ by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fintype.sum_sum_type]
    rfl
  have hpt : (fun p : EuclideanSpace ℝ (Fin L ⊕ Fin L) × EuclideanSpace ℝ (Fin L ⊕ Fin L) ↦
      Complex.exp (↑(inner ℝ (e2CLM p) t) * Complex.I)) =
      fun p ↦ Complex.exp (↑(inner ℝ p.1 (φ t).1) * Complex.I) *
        Complex.exp (↑(inner ℝ p.2 (φ t).2) * Complex.I) := by
    ext p
    rw [hinner p, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [hpt, integral_prod_mul
    (fun x : EuclideanSpace ℝ (Fin L ⊕ Fin L) ↦ Complex.exp (↑(inner ℝ x (φ t).1) * Complex.I))
    (fun y : EuclideanSpace ℝ (Fin L ⊕ Fin L) ↦ Complex.exp (↑(inner ℝ y (φ t).2) * Complex.I))]
  have hcf1 : ∫ x : EuclideanSpace ℝ (Fin L ⊕ Fin L),
      Complex.exp (↑(inner ℝ x (φ t).1) * Complex.I)
        ∂stdGaussian (EuclideanSpace ℝ (Fin L ⊕ Fin L)) =
      charFun (stdGaussian (EuclideanSpace ℝ (Fin L ⊕ Fin L))) (φ t).1 := by
    rw [charFun_apply]
  have hcf2 : ∫ x : EuclideanSpace ℝ (Fin L ⊕ Fin L),
      Complex.exp (↑(inner ℝ x (φ t).2) * Complex.I)
        ∂stdGaussian (EuclideanSpace ℝ (Fin L ⊕ Fin L)) =
      charFun (stdGaussian (EuclideanSpace ℝ (Fin L ⊕ Fin L))) (φ t).2 := by
    rw [charFun_apply]
  rw [hcf1, hcf2, charFun_stdGaussian, charFun_stdGaussian, ← Complex.exp_add]
  have hnorm_sq : ‖(φ t).1‖ ^ 2 + ‖(φ t).2‖ ^ 2 = ‖t‖ ^ 2 := by
    simp only [φ, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
    rfl
  have hnorm_c : (‖(φ t).1‖ : ℂ) ^ 2 + (‖(φ t).2‖ : ℂ) ^ 2 = (‖t‖ : ℂ) ^ 2 := by
    exact_mod_cast hnorm_sq
  congr 1
  linear_combination -hnorm_c / 2

/-- `perturbToReal L` has law `stdGaussian (EuclideanSpace ℝ (PerturbIdx L))` under
`channelPerturbMeasure L`. -/
theorem hasLaw_perturbToReal (L : ℕ) :
    HasLaw (perturbToReal L) (stdGaussian (EuclideanSpace ℝ (PerturbIdx L)))
      (channelPerturbMeasure L) :=
  ⟨(perturbToReal L).continuous.aemeasurable, map_perturbToReal_channelPerturbMeasure L⟩

/-! ### Complex Gaussian coordinate independence and moments up to degree 4 -/

/-- All-finite-order `MemLp` predicate used to close polynomial integrability over Gaussian laws. -/
def AllFiniteMemLp {Ω : Type*} [MeasurableSpace Ω] (f : Ω → ℂ) (μ : Measure Ω) : Prop :=
  ∀ p : ℝ≥0∞, p ≠ 0 → p ≠ ⊤ → MemLp f p μ

theorem allFiniteMemLp_const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (c : ℂ) : AllFiniteMemLp (fun _ ↦ c) μ :=
  fun _ _ _ ↦ memLp_const c

theorem AllFiniteMemLp.add {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℂ}
    (hf : AllFiniteMemLp f μ) (hg : AllFiniteMemLp g μ) :
    AllFiniteMemLp (fun ω ↦ f ω + g ω) μ :=
  fun p hp0 hp ↦ (hf p hp0 hp).add (hg p hp0 hp)

theorem AllFiniteMemLp.sub {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℂ}
    (hf : AllFiniteMemLp f μ) (hg : AllFiniteMemLp g μ) :
    AllFiniteMemLp (fun ω ↦ f ω - g ω) μ :=
  fun p hp0 hp ↦ (hf p hp0 hp).sub (hg p hp0 hp)

theorem AllFiniteMemLp.star {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : Ω → ℂ}
    (hf : AllFiniteMemLp f μ) : AllFiniteMemLp (fun ω ↦ star (f ω)) μ :=
  fun p hp0 hp ↦ (hf p hp0 hp).star

theorem AllFiniteMemLp.mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℂ}
    (hf : AllFiniteMemLp f μ) (hg : AllFiniteMemLp g μ) :
    AllFiniteMemLp (fun ω ↦ f ω * g ω) μ := by
  intro p hp0 hp
  have h2p0 : (2 * p) ≠ 0 := mul_ne_zero (by norm_num) hp0
  have h2p : (2 * p) ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hp
  have htrip : ENNReal.HolderTriple (2 * p) (2 * p) p := by
    refine ⟨?_⟩
    have h2inv : (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
    calc (2 * p)⁻¹ + (2 * p)⁻¹
        = 2 * (2 * p)⁻¹ := (two_mul _).symm
      _ = 2 * ((2 : ℝ≥0∞)⁻¹ * p⁻¹) := by
          rw [ENNReal.mul_inv (by left; norm_num) (by left; norm_num)]
      _ = ((2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹) * p⁻¹ := (mul_assoc _ _ _).symm
      _ = p⁻¹ := by rw [h2inv, one_mul]
  exact (hf (2 * p) h2p0 h2p).fun_mul (hg (2 * p) h2p0 h2p)

theorem AllFiniteMemLp.integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {f : Ω → ℂ}
    (hf : AllFiniteMemLp f μ) : Integrable f μ :=
  (hf 1 one_ne_zero (by simp)).integrable le_rfl

theorem allFiniteMemLp_eval_stdComplexGaussian (L : ℕ) (i : Fin L) :
    AllFiniteMemLp (fun z : Fin L → ℂ ↦ z i) (stdComplexGaussian L) := by
  intro p _ hp
  rw [stdComplexGaussian_def]
  exact TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 1 i p hp

theorem allFiniteMemLp_fst_eval_channelPerturb (L : ℕ) (i : Fin L) :
    AllFiniteMemLp (fun p : (Fin L → ℂ) × (Fin L → ℂ) ↦ p.1 i) (channelPerturbMeasure L) := by
  intro r hr0 hr
  rw [channelPerturbMeasure_def]
  exact (allFiniteMemLp_eval_stdComplexGaussian L i r hr0 hr).comp_measurePreserving
    MeasureTheory.measurePreserving_fst

theorem allFiniteMemLp_snd_eval_channelPerturb (L : ℕ) (i : Fin L) :
    AllFiniteMemLp (fun p : (Fin L → ℂ) × (Fin L → ℂ) ↦ p.2 i) (channelPerturbMeasure L) := by
  intro r hr0 hr
  rw [channelPerturbMeasure_def]
  exact (allFiniteMemLp_eval_stdComplexGaussian L i r hr0 hr).comp_measurePreserving
    MeasureTheory.measurePreserving_snd

/-- Coordinates `z i` (`i : Fin L`) are mutually independent under `stdComplexGaussian L`. -/
theorem iIndepFun_eval_stdComplexGaussian (L : ℕ) :
    iIndepFun (fun (i : Fin L) (z : Fin L → ℂ) ↦ z i) (stdComplexGaussian L) := by
  let X : Fin L → Fin 2 → (Fin L → ℂ) → ℝ := fun i k z ↦
    if k = 0 then √2 * (z i).re else √2 * (z i).im
  have hgl : HasGaussianLaw (fun z i k ↦ X i k z) (stdComplexGaussian L) := by
    let T : (Fin L → ℂ) →L[ℝ] (Fin L → Fin 2 → ℝ) :=
      { toFun := fun z i k ↦ X i k z
        map_add' := fun z w ↦ by
          ext i k
          fin_cases k <;> simp [X, mul_add]
        map_smul' := fun r z ↦ by
          ext i k
          fin_cases k <;> (simp [X]; ring)
        cont := continuous_pi fun i ↦ continuous_pi fun k ↦ by
          dsimp only [X]; split_ifs <;> fun_prop }
    change HasGaussianLaw T (stdComplexGaussian L)
    have hgauss : IsGaussian (stdComplexGaussian L) := by
      rw [stdComplexGaussian_def]
      exact TauCeti.Probability.isGaussian_properComplexGaussianMeasure 0 1
    have hid : HasGaussianLaw (id : (Fin L → ℂ) → Fin L → ℂ) (stdComplexGaussian L) :=
      IsGaussian.hasGaussianLaw_id
    exact hid.map T
  have hcov : ∀ i j : Fin L, i ≠ j → ∀ k l : Fin 2,
      cov[X i k, X j l; stdComplexGaussian L] = 0 := by
    intro i j hij k l
    let idx : Fin L → Fin 2 → Fin L ⊕ Fin L := fun r s ↦
      if s = 0 then Sum.inl r else Sum.inr r
    have hidx_ne : idx i k ≠ idx j l := by
      fin_cases k <;> fin_cases l <;> simp [idx, hij]
    have hX_eq : ∀ r s (z : Fin L → ℂ),
        X r s z = complexVecToReal L z (idx r s) := by
      intro r s z
      fin_cases s <;> simp [X, idx]
    have hcov_map : cov[X i k, X j l; stdComplexGaussian L] =
        cov[fun x : EuclideanSpace ℝ (Fin L ⊕ Fin L) ↦ x (idx i k),
          fun x : EuclideanSpace ℝ (Fin L ⊕ Fin L) ↦ x (idx j l);
          stdGaussian (EuclideanSpace ℝ (Fin L ⊕ Fin L))] := by
      have hi_eq : X i k = fun z ↦ complexVecToReal L z (idx i k) := funext (hX_eq i k)
      have hj_eq : X j l = fun z ↦ complexVecToReal L z (idx j l) := funext (hX_eq j l)
      rw [hi_eq, hj_eq, ← map_complexVecToReal_stdComplexGaussian L]
      exact (covariance_map_fun
        (PiLp.continuous_apply 2 (fun _ ↦ ℝ) (idx i k)).aestronglyMeasurable
        (PiLp.continuous_apply 2 (fun _ ↦ ℝ) (idx j l)).aestronglyMeasurable
        (complexVecToReal L).continuous.aemeasurable).symm
    rw [hcov_map, ← multivariateGaussian_zero_one,
      covariance_eval_multivariateGaussian Matrix.PosSemidef.one]
    simp [hidx_ne]
  have hind := hgl.iIndepFun_of_covariance_eval hcov
  let g : Fin L → (Fin 2 → ℝ) → ℂ := fun _ v ↦
    ((v 0 : ℂ) + (v 1 : ℂ) * Complex.I) / (√2 : ℂ)
  have hg_meas : ∀ i, Measurable (g i) := fun _ ↦ by fun_prop
  have hcomp := hind.comp g hg_meas
  refine hcomp.congr fun i ↦ Filter.Eventually.of_forall fun z ↦ ?_
  simp only [g, X]
  apply Complex.ext <;> simp

/-- Expectation of a finite product of coordinate functions factors across `i : Fin L` under
`stdComplexGaussian L`. -/
theorem integral_prod_eval_stdComplexGaussian (L : ℕ) (f : Fin L → ℂ → ℂ)
    (hf : ∀ i, AEStronglyMeasurable (f i) ((stdComplexGaussian L).map (fun z ↦ z i))) :
    ∫ z : Fin L → ℂ, ∏ i, f i (z i) ∂stdComplexGaussian L =
      ∏ i, ∫ z : Fin L → ℂ, f i (z i) ∂stdComplexGaussian L :=
  (iIndepFun_eval_stdComplexGaussian L).integral_fun_prod_comp
    (fun i ↦ (continuous_apply i).aemeasurable) hf

/-- Any monomial `z i ^ p * star (z i) ^ q` with `p ≠ q` and `|p - q| ≤ 4` has zero expectation
under `stdComplexGaussian L`. -/
theorem integral_pow_mul_conj_pow_eq_zero_stdComplexGaussian (L : ℕ) (i : Fin L) {p q : ℕ}
    (hpq : p ≠ q) (hbound : (p - q) ≤ 4 ∧ (q - p) ≤ 4) :
    ∫ z : Fin L → ℂ, z i ^ p * star (z i) ^ q ∂stdComplexGaussian L = 0 := by
  let u : ℂ := ((1 : ℂ) + Complex.I) / (√2 : ℂ)
  have hu_sq : Complex.normSq u = 1 := by
    simp only [u, Complex.normSq_div, Complex.normSq_add, Complex.normSq_one, Complex.normSq_I,
      Complex.conj_I, mul_neg, Complex.normSq_ofReal]
    rw [← sq, Real.sq_sqrt (by norm_num)]
    norm_num
  have hu_norm : ‖u‖ = 1 := by
    have h1 : ‖u‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, hu_sq]
    nlinarith [norm_nonneg u]
  have hrot : (stdComplexGaussian L).map (fun z ↦ u • z) = stdComplexGaussian L := by
    rw [stdComplexGaussian_def]
    exact TauCeti.Probability.properComplexGaussianMeasure_centered_rotation 1 hu_norm
  have hint_eq : ∫ z : Fin L → ℂ, z i ^ p * star (z i) ^ q ∂stdComplexGaussian L =
      (u ^ p * star u ^ q) *
        ∫ z : Fin L → ℂ, z i ^ p * star (z i) ^ q ∂stdComplexGaussian L := by
    have hcont : Continuous (fun z : Fin L → ℂ ↦ z i ^ p * star (z i) ^ q) := by fun_prop
    calc ∫ z : Fin L → ℂ, z i ^ p * star (z i) ^ q ∂stdComplexGaussian L
        = ∫ z : Fin L → ℂ, z i ^ p * star (z i) ^ q
            ∂((stdComplexGaussian L).map (fun z ↦ u • z)) := by rw [hrot]
      _ = ∫ z : Fin L → ℂ, (u * z i) ^ p * star (u * z i) ^ q ∂stdComplexGaussian L := by
            rw [integral_map (by fun_prop) hcont.aestronglyMeasurable]
            rfl
      _ = ∫ z : Fin L → ℂ, (u ^ p * star u ^ q) * (z i ^ p * star (z i) ^ q)
            ∂stdComplexGaussian L := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
            simp only [mul_pow, star_mul]
            ring
      _ = (u ^ p * star u ^ q) *
            ∫ z : Fin L → ℂ, z i ^ p * star (z i) ^ q ∂stdComplexGaussian L :=
            integral_const_mul _ _
  have hconst_ne : u ^ p * star u ^ q ≠ 1 := by
    have hu_mul : u * star u = 1 := by
      rw [Complex.star_def, Complex.mul_conj, hu_sq]
      norm_num
    have hu2 : u ^ 2 = Complex.I := by
      apply Complex.ext
      · simp only [u, sq, Complex.div_ofReal_re, Complex.mul_re, Complex.add_re, Complex.one_re,
          Complex.I_re]
        norm_num
      · simp only [u, sq, Complex.div_ofReal_im, Complex.mul_im, Complex.add_im,
          Complex.one_im, Complex.I_im]
        norm_num
        rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
        norm_num
    have hpow_ne : ∀ d : ℕ, 1 ≤ d → d ≤ 4 → u ^ d ≠ 1 ∧ star u ^ d ≠ 1 := by
      intro d hd1 hd4
      interval_cases d
      · constructor <;> intro h
        · have := congrArg Complex.re h; simp [u] at this
        · have := congrArg Complex.re h; simp [u] at this
      · have hus2 : star u ^ 2 = -Complex.I := by rw [← star_pow, hu2]; simp
        rw [hu2, hus2]
        exact ⟨by simp [Complex.ext_iff], by simp [Complex.ext_iff]⟩
      · have hu3 : u ^ 3 = (-(1 : ℂ) + Complex.I) / (√2 : ℂ) := by
          rw [pow_succ, hu2]
          apply Complex.ext
          · simp [u]; ring
          · simp [u]
        have hus3 : star u ^ 3 = (-(1 : ℂ) - Complex.I) / (√2 : ℂ) := by
          rw [← star_pow, hu3]
          apply Complex.ext
          · simp
          · simp
        rw [hu3, hus3]
        constructor <;> intro h
        · have := congrArg Complex.re h
          simp only [Complex.div_ofReal_re, Complex.add_re, Complex.neg_re, Complex.one_re,
            Complex.I_re, add_zero] at this
          linarith [Real.sqrt_pos.mpr zero_lt_two,
            div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0) (Real.sqrt_nonneg 2)]
        · have := congrArg Complex.re h
          simp only [Complex.div_ofReal_re, Complex.sub_re, Complex.neg_re, Complex.one_re,
            Complex.I_re, sub_zero] at this
          linarith [Real.sqrt_pos.mpr zero_lt_two,
            div_nonpos_of_nonpos_of_nonneg (by norm_num : (-1 : ℝ) ≤ 0) (Real.sqrt_nonneg 2)]
      · have hu4 : u ^ 4 = -1 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hu2]; simp
        have hus4 : star u ^ 4 = -1 := by rw [← star_pow, hu4]; simp
        rw [hu4, hus4]
        norm_num
    rcases lt_or_gt_of_ne hpq with hlt | hlt
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      have hk4 : k + 1 ≤ 4 := by omega
      have heq : u ^ p * star u ^ (p + k + 1) = star u ^ (k + 1) := by
        rw [show p + k + 1 = p + (k + 1) by omega, pow_add, ← mul_assoc, ← mul_pow, hu_mul,
          one_pow, one_mul]
      rw [heq]
      exact (hpow_ne (k + 1) hk1 hk4).2
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hlt
      have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      have hk4 : k + 1 ≤ 4 := by omega
      have heq : u ^ (q + k + 1) * star u ^ q = u ^ (k + 1) := by
        rw [show q + k + 1 = (k + 1) + q by omega, pow_add, mul_assoc, ← mul_pow, hu_mul,
          one_pow, mul_one]
      rw [heq]
      exact (hpow_ne (k + 1) hk1 hk4).1
  have hsub : (1 - u ^ p * star u ^ q) *
      ∫ z : Fin L → ℂ, z i ^ p * star (z i) ^ q ∂stdComplexGaussian L = 0 := by
    rw [sub_mul, one_mul, ← hint_eq, sub_self]
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hconst_ne.symm)

/-- Second moment `∫ z, ‖z i‖ ^ 2 ∂stdComplexGaussian L = 1`. -/
theorem integral_normSq_stdComplexGaussian (L : ℕ) (i : Fin L) :
    ∫ z : Fin L → ℂ, ‖z i‖ ^ 2 ∂stdComplexGaussian L = 1 := by
  rw [stdComplexGaussian_def]
  simpa using TauCeti.Probability.integral_norm_sq_sub_eval_properComplexGaussianMeasure
    (0 : Fin L → ℂ) (Matrix.PosSemidef.one : (1 : Matrix (Fin L) (Fin L) ℂ).PosSemidef) i

/-- Fourth moment `∫ z, ‖z i‖ ^ 4 ∂stdComplexGaussian L = 2` for `z ~ CN(0, I_L)`. -/
theorem integral_normSq_sq_stdComplexGaussian (L : ℕ) (i : Fin L) :
    ∫ z : Fin L → ℂ, ‖z i‖ ^ 4 ∂stdComplexGaussian L = 2 := by
  let S : EuclideanSpace ℝ (Fin L ⊕ Fin L) → ℝ := fun x ↦
    ((x (Sum.inl i) ^ 2 + x (Sum.inr i) ^ 2) / 2) ^ 2
  have hpt : ∀ z : Fin L → ℂ, ‖z i‖ ^ 4 = S (complexVecToReal L z) := fun z ↦ by
    have h2 : ‖z i‖ ^ 2 = (complexVecToReal L z (Sum.inl i) ^ 2 +
        complexVecToReal L z (Sum.inr i) ^ 2) / 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, complexVecToReal_apply_inl,
        complexVecToReal_apply_inr]
      ring_nf
      rw [Real.sq_sqrt (by norm_num)]
      ring
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, h2]
  simp_rw [hpt]
  have hcontS : Continuous S := by fun_prop
  rw [← integral_map (complexVecToReal L).continuous.aemeasurable hcontS.aestronglyMeasurable,
    map_complexVecToReal_stdComplexGaussian L, ← map_pi_eq_stdGaussian (ι := Fin L ⊕ Fin L)]
  rw [integral_map (WithLp.measurable_toLp 2 (Fin L ⊕ Fin L → ℝ)).aemeasurable
    hcontS.aestronglyMeasurable]
  have hrew : (fun u : Fin L ⊕ Fin L → ℝ ↦ S (WithLp.toLp 2 u)) =
      fun u ↦ (1 / 4 : ℝ) * (u (Sum.inl i) ^ 4) +
        (1 / 2 : ℝ) * (u (Sum.inl i) ^ 2 * u (Sum.inr i) ^ 2) +
        (1 / 4 : ℝ) * (u (Sum.inr i) ^ 4) := by
    ext u
    simp only [S]
    ring
  let μ : Measure (Fin L ⊕ Fin L → ℝ) := Measure.pi fun _ ↦ (gaussianReal 0 1 : Measure ℝ)
  have hind : iIndepFun (fun (k : Fin L ⊕ Fin L) (u : Fin L ⊕ Fin L → ℝ) ↦ u k) μ :=
    iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  have hpow_int : ∀ k (m : ℕ), Integrable (fun u : Fin L ⊕ Fin L → ℝ ↦ u k ^ m) μ := fun k m ↦ by
    have hm : MeasurePreserving (fun u : Fin L ⊕ Fin L → ℝ ↦ u k) μ (gaussianReal 0 1) :=
      measurePreserving_eval _ k
    have hg : IsGaussian (gaussianReal 0 1) := inferInstance
    have hmem : ∀ p : ℝ≥0∞, p ≠ 0 → p ≠ ⊤ → MemLp (fun t : ℝ ↦ t) p (gaussianReal 0 1) :=
      fun p _ hp ↦ hg.memLp_id (gaussianReal 0 1) p hp
    have hpow_mem : ∀ r : ℕ, ∀ p : ℝ≥0∞, p ≠ 0 → p ≠ ⊤ →
        MemLp (fun t : ℝ ↦ t ^ r) p (gaussianReal 0 1) := by
      intro r
      induction r with
      | zero => intro p _ _; simpa using memLp_const (1 : ℝ)
      | succ r ih =>
        intro p hp0 hp
        have h2p0 : (2 * p) ≠ 0 := mul_ne_zero (by norm_num) hp0
        have h2p : (2 * p) ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hp
        have htrip : ENNReal.HolderTriple (2 * p) (2 * p) p := by
          refine ⟨?_⟩
          have h2inv : (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 1 :=
            ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
          calc (2 * p)⁻¹ + (2 * p)⁻¹
              = 2 * (2 * p)⁻¹ := (two_mul _).symm
            _ = 2 * ((2 : ℝ≥0∞)⁻¹ * p⁻¹) := by
                rw [ENNReal.mul_inv (by left; norm_num) (by left; norm_num)]
            _ = ((2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹) * p⁻¹ := (mul_assoc _ _ _).symm
            _ = p⁻¹ := by rw [h2inv, one_mul]
        simpa [pow_succ'] using (hmem (2 * p) h2p0 h2p).fun_mul (ih (2 * p) h2p0 h2p)
    exact ((hpow_mem m 1 one_ne_zero (by simp)).comp_measurePreserving hm).integrable le_rfl
  have hmul_int : Integrable (fun u : Fin L ⊕ Fin L → ℝ ↦ u (Sum.inl i) ^ 2 * u (Sum.inr i) ^ 2)
      μ := by
    have hind2 : IndepFun (fun u : Fin L ⊕ Fin L → ℝ ↦ u (Sum.inl i) ^ 2)
        (fun u : Fin L ⊕ Fin L → ℝ ↦ u (Sum.inr i) ^ 2) μ :=
      (hind.indepFun Sum.inl_ne_inr).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    exact hind2.integrable_mul (hpow_int _ 2) (hpow_int _ 2)
  have hu2 : ∀ k, ∫ u : Fin L ⊕ Fin L → ℝ, u k ^ 2 ∂μ = 1 := fun k ↦ by
    have hm : MeasurePreserving (fun u : Fin L ⊕ Fin L → ℝ ↦ u k) μ (gaussianReal 0 1) :=
      measurePreserving_eval _ k
    have h1 : ∫ y : ℝ, y ^ 2 ∂(μ.map fun u ↦ u k) = ∫ u : Fin L ⊕ Fin L → ℝ, u k ^ 2 ∂μ :=
      integral_map (measurable_pi_apply k).aemeasurable (continuous_pow 2).aestronglyMeasurable
    rw [← h1, hm.map_eq]
    simpa using TauCeti.Probability.integral_sq_gaussianReal 0 1
  have hu4 : ∀ k, ∫ u : Fin L ⊕ Fin L → ℝ, u k ^ 4 ∂μ = 3 := fun k ↦ by
    have hm : MeasurePreserving (fun u : Fin L ⊕ Fin L → ℝ ↦ u k) μ (gaussianReal 0 1) :=
      measurePreserving_eval _ k
    have h1 : ∫ y : ℝ, y ^ 4 ∂(μ.map fun u ↦ u k) = ∫ u : Fin L ⊕ Fin L → ℝ, u k ^ 4 ∂μ :=
      integral_map (measurable_pi_apply k).aemeasurable (continuous_pow 4).aestronglyMeasurable
    rw [← h1, hm.map_eq]
    simpa using TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 1
  have hmix : ∫ u : Fin L ⊕ Fin L → ℝ, u (Sum.inl i) ^ 2 * u (Sum.inr i) ^ 2 ∂μ = 1 := by
    have hind2 : IndepFun (fun u : Fin L ⊕ Fin L → ℝ ↦ u (Sum.inl i) ^ 2)
        (fun u : Fin L ⊕ Fin L → ℝ ↦ u (Sum.inr i) ^ 2) μ :=
      (hind.indepFun Sum.inl_ne_inr).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
    rw [hind2.integral_fun_mul_eq_mul_integral
        (measurable_pi_apply _ |>.pow_const 2).aestronglyMeasurable
        (measurable_pi_apply _ |>.pow_const 2).aestronglyMeasurable,
      hu2 (Sum.inl i), hu2 (Sum.inr i), one_mul]
  change ∫ u : Fin L ⊕ Fin L → ℝ, S (WithLp.toLp 2 u) ∂μ = 2
  rw [hrew,
    integral_add
      (f := fun u : Fin L ⊕ Fin L → ℝ ↦
        (1 / 4 : ℝ) * (u (Sum.inl i) ^ 4) +
          (1 / 2 : ℝ) * (u (Sum.inl i) ^ 2 * u (Sum.inr i) ^ 2))
      (g := fun u : Fin L ⊕ Fin L → ℝ ↦ (1 / 4 : ℝ) * (u (Sum.inr i) ^ 4))
      ((hpow_int _ 4).const_mul _ |>.add (hmul_int.const_mul _)) ((hpow_int _ 4).const_mul _),
    integral_add
      (f := fun u : Fin L ⊕ Fin L → ℝ ↦ (1 / 4 : ℝ) * (u (Sum.inl i) ^ 4))
      (g := fun u : Fin L ⊕ Fin L → ℝ ↦ (1 / 2 : ℝ) * (u (Sum.inl i) ^ 2 * u (Sum.inr i) ^ 2))
      ((hpow_int _ 4).const_mul _) (hmul_int.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    hu4 (Sum.inl i), hu4 (Sum.inr i), hmix]
  norm_num

/-- Variance of `‖z i‖ ^ 2 - 1`: `∫ z, (‖z i‖ ^ 2 - 1) ^ 2 ∂stdComplexGaussian L = 1`. -/
theorem integral_normSq_sub_one_sq_stdComplexGaussian (L : ℕ) (i : Fin L) :
    ∫ z : Fin L → ℂ, (‖z i‖ ^ 2 - 1) ^ 2 ∂stdComplexGaussian L = 1 := by
  have hrew : (fun z : Fin L → ℂ ↦ (‖z i‖ ^ 2 - 1) ^ 2) =
      fun z ↦ ‖z i‖ ^ 4 - 2 * ‖z i‖ ^ 2 + 1 := by
    ext z; ring
  have h2 : Integrable (fun z : Fin L → ℂ ↦ ‖z i‖ ^ 2) (stdComplexGaussian L) := by
    rw [stdComplexGaussian_def]
    simpa using TauCeti.Probability.integrable_norm_sq_sub_eval_properComplexGaussianMeasure
      (0 : Fin L → ℂ) (1 : Matrix (Fin L) (Fin L) ℂ) i
  have h4 : Integrable (fun z : Fin L → ℂ ↦ ‖z i‖ ^ 4) (stdComplexGaussian L) := by
    have hmem : MemLp (fun z : Fin L → ℂ ↦ z i) 4 (stdComplexGaussian L) := by
      rw [stdComplexGaussian_def]
      exact TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0 1 i 4 (by simp)
    simpa [Real.rpow_natCast] using hmem.integrable_norm_rpow (by norm_num) (by simp)
  rw [hrew,
    integral_add
      (f := fun z : Fin L → ℂ ↦ ‖z i‖ ^ 4 - 2 * ‖z i‖ ^ 2)
      (g := fun _ : Fin L → ℂ ↦ (1 : ℝ))
      (h4.sub (h2.const_mul 2)) (integrable_const 1),
    integral_sub h4 (h2.const_mul 2), integral_const_mul,
    integral_normSq_sq_stdComplexGaussian, integral_normSq_stdComplexGaussian, integral_const]
  simp [Measure.real]

end Papers.arxiv_2101_06907

end
