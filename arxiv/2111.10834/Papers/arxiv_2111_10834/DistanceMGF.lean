module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mireille Boutin, Kindyl King, Uli Walther,
   "The shape of a Gaussian mixture is characterized by the probability density of the distance
   between two samples", arXiv:2111.10834, https://arxiv.org/abs/2111.10834. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mireille Boutin, Kindyl King, Uli Walther,
"The shape of a Gaussian mixture is characterized by the probability density of the distance
between two samples", arXiv:2111.10834, https://arxiv.org/abs/2111.10834. Original paper
copyright (c) 2021 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Basic
public import TauCeti.Probability.Distributions.Gaussian.Mixture.Multivariate

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Squared-Distance Distribution and Moment Generating Function of Gaussian Mixtures

This module formalizes the probability law and density $r(\Delta)$ of the squared Euclidean
distance $\Delta = \|x_1 - x_2\|^2$ between two independent samples $x_1, x_2 \sim \rho$, proves
that $r(\Delta)$ exists as a Lebesgue probability density whenever $d \ge 1$ and the mixture
components are positive definite, derives the closed-form moment generating function
$M(t) = \mathbb{E}[e^{t\Delta}]$ for $t < 1/4$, and extracts equality of all weighted power sums
of squared pairwise mean distances from equality of the distance distributions.

## Main declarations

- `Papers.arxiv_2111_10834.squaredDistanceLaw`: pushforward probability measure of
  $(x_1, x_2) \mapsto \|x_1 - x_2\|^2$ under the independent product measure $\mu \otimes \mu$.
- `Papers.arxiv_2111_10834.IsSquaredDistancePDF`: predicate asserting that $r : \mathbb{R} \to
  \mathbb{R}$ is a measurable nonnegative Lebesgue density for `squaredDistanceLaw μ`.
- `Papers.arxiv_2111_10834.squaredDistanceLaw_eq_of_isSquaredDistancePDF_ae_eq`: almost-everywhere
  equality of squared-distance densities implies equality of `squaredDistanceLaw`.
- `Papers.arxiv_2111_10834.exists_isSquaredDistancePDF_of_pos_dim`: for $1 \le d$, every
  multivariate Gaussian mixture with positive-definite component covariances admits a Lebesgue
  squared-distance density $r(\Delta)$.
- `Papers.arxiv_2111_10834.mgf_sub_sq_gaussianReal`,
  `Papers.arxiv_2111_10834.mgf_squaredDistance_multivariateGaussian`,
  `Papers.arxiv_2111_10834.mgf_squaredDistanceLaw_gaussianMixture`: exact closed-form MGFs
  $M_{ij}(t) = (1 - 4t)^{-d/2} \exp(t \|\mu_i - \mu_j\|^2 / (1 - 4t))$ and
  $M(t) = \sum_{i,j} \pi_i \pi_j M_{ij}(t)$ for $t < 1/4$.
- `Papers.arxiv_2111_10834.sum_mul_norm_sq_pow_eq_of_squaredDistanceLaw_eq`: Taylor-coefficient
  extraction showing that equal squared-distance laws determine all weighted power sums
  $\sum_{i,j} \pi_i \pi_j \|\mu_i - \mu_j\|^{2n}$ for every $n \in \mathbb{N}$.

## Source correspondence

- Section 2 (`Problem Statement`, `main.tex` lines 100–118): `squaredDistanceLaw`,
  `IsSquaredDistancePDF`, `exists_isSquaredDistancePDF_of_pos_dim`.
- Section 3 (`main.tex` lines 135–160) & Section 4 (`main.tex` lines 185–205):
  `mgf_sub_sq_gaussianReal`, `mgf_squaredDistance_multivariateGaussian`,
  `mgf_squaredDistanceLaw_gaussianMixture`, `sum_mul_norm_sq_pow_eq_of_squaredDistanceLaw_eq`.

## Formalization Notes

- In `main.tex` lines 148–153 and 197–200, the prefactor in $M_{ij}(t)$ is written with the
  one-dimensional exponent $(1 - 4t)^{-1/2}$ rather than the $d$-dimensional exponent
  $(1 - 4t)^{-d/2}$; `mgf_squaredDistance_multivariateGaussian` proves the exact $d$-dimensional
  formula $(1 - 4t)^{-(d : \mathbb{R}) / 2} \exp(t \|\mu_i - \mu_j\|^2 / (1 - 4t))$.
-/

@[expose] public section

open Convexity MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal

namespace Papers.arxiv_2111_10834

section DistanceDistribution

/-- The probability distribution of the squared Euclidean distance $\Delta = \|x_1 - x_2\|^2$ for
two independent samples $x_1, x_2$ drawn from a measure `μ` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def squaredDistanceLaw {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) : Measure ℝ :=
  (μ.prod μ).map fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ‖p.1 - p.2‖ ^ 2

/-- Unfolding equation for `squaredDistanceLaw`. -/
theorem squaredDistanceLaw_def {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d))) :
    squaredDistanceLaw μ =
      (μ.prod μ).map fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ‖p.1 - p.2‖ ^ 2 :=
  rfl

instance isProbabilityMeasure_squaredDistanceLaw {d : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (squaredDistanceLaw μ) := by
  refine ⟨?_⟩
  rw [squaredDistanceLaw_def, Measure.map_apply (by fun_prop) MeasurableSet.univ]
  simp [measure_univ]

/-- Predicate stating that `r : ℝ → ℝ` is a probability density function with respect to Lebesgue
measure for `squaredDistanceLaw μ`. -/
def IsSquaredDistancePDF {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (r : ℝ → ℝ) : Prop :=
  Measurable r ∧ (∀ Δ : ℝ, 0 ≤ r Δ) ∧
    squaredDistanceLaw μ = volume.withDensity fun Δ ↦ ENNReal.ofReal (r Δ)

/-- Unfolding lemma for `IsSquaredDistancePDF`. -/
theorem isSquaredDistancePDF_iff {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    (r : ℝ → ℝ) :
    IsSquaredDistancePDF μ r ↔
      Measurable r ∧ (∀ Δ : ℝ, 0 ≤ r Δ) ∧
        squaredDistanceLaw μ = volume.withDensity fun Δ ↦ ENNReal.ofReal (r Δ) :=
  Iff.rfl

/-- Two measures whose squared-distance densities agree Lebesgue-almost everywhere have the exact
same `squaredDistanceLaw`. -/
theorem squaredDistanceLaw_eq_of_isSquaredDistancePDF_ae_eq {d : ℕ}
    {μ μ' : Measure (EuclideanSpace ℝ (Fin d))} {r r' : ℝ → ℝ}
    (hr : IsSquaredDistancePDF μ r) (hr' : IsSquaredDistancePDF μ' r')
    (hae : r =ᵐ[volume] r') :
    squaredDistanceLaw μ = squaredDistanceLaw μ' := by
  rw [hr.2.2, hr'.2.2]
  refine withDensity_congr_ae ?_
  filter_upwards [hae] with Δ hΔ
  rw [hΔ]

private lemma volume_preimage_sub_sq_add_eq_zero {N : Set ℝ} (hN : volume N = 0) (c r₀ : ℝ) :
    volume {t : ℝ | (t - c) ^ 2 + r₀ ∈ N} = 0 := by
  let S₁ : Set ℝ := (fun u ↦ c + Real.sqrt (u - r₀)) '' (N ∩ Set.Ioi r₀)
  let S₂ : Set ℝ := (fun u ↦ c - Real.sqrt (u - r₀)) '' (N ∩ Set.Ioi r₀)
  have hsub : {t : ℝ | (t - c) ^ 2 + r₀ ∈ N} ⊆ {c} ∪ (S₁ ∪ S₂) := by
    intro t ht
    by_cases htc : t = c
    · exact Or.inl htc
    · right
      have hpos : r₀ < (t - c) ^ 2 + r₀ := by
        have hsq : 0 < (t - c) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr htc)
        linarith
      have hmem : (t - c) ^ 2 + r₀ ∈ N ∩ Set.Ioi r₀ := ⟨ht, hpos⟩
      have hsqrt : Real.sqrt (((t - c) ^ 2 + r₀) - r₀) = |t - c| := by
        rw [add_sub_cancel_right, Real.sqrt_sq_eq_abs]
      rcases le_total 0 (t - c) with hge | hle
      · left
        refine ⟨(t - c) ^ 2 + r₀, hmem, ?_⟩
        dsimp only
        rw [hsqrt, abs_of_nonneg hge]
        ring
      · right
        refine ⟨(t - c) ^ 2 + r₀, hmem, ?_⟩
        dsimp only
        rw [hsqrt, abs_of_nonpos hle]
        ring
  have hnull_ioi : volume (N ∩ Set.Ioi r₀) = 0 := measure_mono_null Set.inter_subset_left hN
  have hdiff : DifferentiableOn ℝ (fun u : ℝ ↦ Real.sqrt (u - r₀)) (Set.Ioi r₀) := by
    intro u hu
    have hne : u - r₀ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hu)
    exact ((differentiableAt_id.sub (differentiableAt_const r₀)).sqrt hne).differentiableWithinAt
  have hS₁ : volume S₁ = 0 := by
    have h1 : DifferentiableOn ℝ (fun u : ℝ ↦ c + Real.sqrt (u - r₀)) (N ∩ Set.Ioi r₀) :=
      (differentiableOn_const c).add (hdiff.mono Set.inter_subset_right)
    exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (μ := volume) h1 hnull_ioi
  have hS₂ : volume S₂ = 0 := by
    have h2 : DifferentiableOn ℝ (fun u : ℝ ↦ c - Real.sqrt (u - r₀)) (N ∩ Set.Ioi r₀) :=
      (differentiableOn_const c).sub (hdiff.mono Set.inter_subset_right)
    exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero (μ := volume) h2 hnull_ioi
  refine measure_mono_null hsub ?_
  rw [measure_union_null (measure_singleton c) (measure_union_null hS₁ hS₂)]

private lemma squaredDistanceLaw_volume_absolutelyContinuous_succ (n : ℕ) :
    ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).prod volume).map
      (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
        ‖p.1 - p.2‖ ^ 2) ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun N hNmeas hN ↦ ?_
  rw [Measure.map_apply (by fun_prop) hNmeas]
  let split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  have hsplit : MeasurePreserving split volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
  have hofLp : MeasurePreserving (@WithLp.ofLp 2 (Fin (n + 1) → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin (n + 1))
  have h1 : MeasurePreserving (split ∘ (@WithLp.ofLp 2 (Fin (n + 1) → ℝ))) volume
      (volume.prod (volume : Measure (Fin n → ℝ))) :=
    hsplit.comp hofLp
  let S : Set (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) :=
    (fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
      ‖p.1 - p.2‖ ^ 2) ⁻¹' N
  have hSmeas : MeasurableSet S := (by fun_prop : Measurable
    fun p : EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1)) ↦
      ‖p.1 - p.2‖ ^ 2) hNmeas
  rw [Measure.prod_apply_symm hSmeas]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  refine Filter.Eventually.of_forall fun x₂ ↦ ?_
  dsimp only
  let E₂ : Set (ℝ × (Fin n → ℝ)) :=
    {z | (z.1 - x₂ 0) ^ 2 + ∑ j : Fin n, (z.2 j - x₂ j.succ) ^ 2 ∈ N}
  have hE₂meas : MeasurableSet E₂ := (by fun_prop : Measurable
    fun z : ℝ × (Fin n → ℝ) ↦
      (z.1 - x₂ 0) ^ 2 + ∑ j : Fin n, (z.2 j - x₂ j.succ) ^ 2) hNmeas
  have hpre₂ : (fun x₁ : EuclideanSpace ℝ (Fin (n + 1)) ↦ (x₁, x₂)) ⁻¹' S =
      (split ∘ (@WithLp.ofLp 2 (Fin (n + 1) → ℝ))) ⁻¹' E₂ := by
    ext x₁
    simp only [S, E₂, Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply]
    have h0 : (split (WithLp.ofLp x₁)).1 = x₁ 0 := rfl
    have hj : ∀ j : Fin n, (split (WithLp.ofLp x₁)).2 j = x₁ j.succ := fun _ ↦ rfl
    simp_rw [h0, hj]
    have hnorm : ‖x₁ - x₂‖ ^ 2 =
        (x₁ 0 - x₂ 0) ^ 2 + ∑ j : Fin n, (x₁ j.succ - x₂ j.succ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
      simp [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [hnorm]
  rw [hpre₂, h1.measure_preimage hE₂meas.nullMeasurableSet, Measure.prod_apply_symm hE₂meas]
  refine lintegral_eq_zero_of_ae_eq_zero ?_
  refine Filter.Eventually.of_forall fun rest ↦ ?_
  exact volume_preimage_sub_sq_add_eq_zero hN (x₂ 0) (∑ j : Fin n, (rest j - x₂ j.succ) ^ 2)

/-- For $1 \le d$, any multivariate Gaussian mixture on $\mathbb{R}^d$ whose positive-weight
components have positive-definite covariance matrices admits a Lebesgue probability density
function $r(\Delta)$ for $\Delta = \|x_1 - x_2\|^2$. -/
theorem exists_isSquaredDistancePDF_of_pos_dim {k d : ℕ} (hd : 1 ≤ d)
    (p : StdSimplex ℝ≥0 (Fin k)) (m : Fin k → EuclideanSpace ℝ (Fin d))
    (S : Fin k → Matrix (Fin d) (Fin d) ℝ)
    (hS : ∀ i, 0 < p.weights i → (S i).PosDef) :
    ∃ r : ℝ → ℝ,
      IsSquaredDistancePDF (TauCeti.Probability.multivariateGaussianMixtureMeasure p m S) r := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  let μ := TauCeti.Probability.multivariateGaussianMixtureMeasure p m S
  have hμ_ac : μ ≪ volume := by
    dsimp only [μ]
    rw [TauCeti.Probability.multivariateGaussianMixtureMeasure_eq_withDensity hS]
    exact withDensity_absolutelyContinuous _ _
  have hprod_ac : μ.prod μ ≪ volume.prod volume := hμ_ac.prod hμ_ac
  have hlaw_ac : squaredDistanceLaw μ ≪ volume :=
    (hprod_ac.map (by fun_prop)).trans (squaredDistanceLaw_volume_absolutelyContinuous_succ n)
  let r : ℝ → ℝ := fun Δ ↦ ((squaredDistanceLaw μ).rnDeriv volume Δ).toReal
  refine ⟨r, (Measure.measurable_rnDeriv _ _).ennreal_toReal, fun _ ↦ ENNReal.toReal_nonneg, ?_⟩
  rw [← Measure.withDensity_rnDeriv_eq (squaredDistanceLaw μ) volume hlaw_ac]
  refine withDensity_congr_ae ?_
  filter_upwards [Measure.rnDeriv_lt_top (squaredDistanceLaw μ) volume] with Δ hΔ
  exact (ENNReal.ofReal_toReal hΔ.ne).symm

end DistanceDistribution

section MomentGeneratingFunction

private lemma indepFun_fst_snd_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    IndepFun (Prod.fst : α × β → α) (Prod.snd : α × β → β) (μ.prod ν) := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  intro s t hs ht
  have hinter : (Prod.fst ⁻¹' s) ∩ (Prod.snd ⁻¹' t) = s ×ˢ t := rfl
  have hfst : Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set β) := by ext; simp
  have hsnd : Prod.snd ⁻¹' t = (Set.univ : Set α) ×ˢ t := by ext; simp
  rw [hinter, hfst, hsnd, Measure.prod_prod, Measure.prod_prod, Measure.prod_prod]
  simp [measure_univ]

/-- One-dimensional squared-difference MGF: if $X_1 \sim \mathcal{N}(\mu_1, 1)$ and
$X_2 \sim \mathcal{N}(\mu_2, 1)$ are independent and $t < 1/4$, then
$$\mathbb{E}[e^{t(X_1 - X_2)^2}] = (1 - 4t)^{-1/2}
\exp\!\left(\frac{t(\mu_1 - \mu_2)^2}{1 - 4t}\right).$$ -/
theorem mgf_sub_sq_gaussianReal (μ₁ μ₂ t : ℝ) (ht : t < 1 / 4) :
    mgf (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2)
      ((gaussianReal μ₁ 1).prod (gaussianReal μ₂ 1)) t =
      (1 - 4 * t) ^ (-(1 : ℝ) / 2) * Real.exp (t * (μ₁ - μ₂) ^ 2 / (1 - 4 * t)) := by
  let P := (gaussianReal μ₁ 1).prod (gaussianReal μ₂ 1)
  have hX₁ : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal μ₁ 1) P :=
    ⟨measurable_fst.aemeasurable, by simp [P]⟩
  have hX₂ : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianReal μ₂ 1) P :=
    ⟨measurable_snd.aemeasurable, by simp [P]⟩
  have hindep : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) P :=
    indepFun_fst_snd_prod _ _
  have hdiff : HasLaw (fun p : ℝ × ℝ ↦ p.1 - p.2) (gaussianReal (μ₁ - μ₂) 2) P := by
    have hneg : HasLaw (fun p : ℝ × ℝ ↦ -p.2) (gaussianReal (-μ₂) 1) P :=
      gaussianReal_neg hX₂
    have hsum := gaussianReal_add_gaussianReal_of_indepFun hindep.neg_right hX₁ hneg
    have h2 : (1 : ℝ≥0) + 1 = 2 := by norm_num
    rw [h2] at hsum
    have hsub_fn : (fun p : ℝ × ℝ ↦ p.1 - p.2) = Prod.fst + -Prod.snd := by
      ext p; exact sub_eq_add_neg p.1 p.2
    rw [hsub_fn]
    exact ⟨by fun_prop, hsum⟩
  have hmgf_map :
      mgf (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) P t =
        mgf (fun z : ℝ ↦ z ^ 2) (gaussianReal (μ₁ - μ₂) 2) t := by
    rw [← hdiff.map_eq, mgf_map hdiff.aemeasurable (by fun_prop)]
    rfl
  rw [hmgf_map, mgf, integral_gaussianReal_eq_integral_smul (by norm_num)]
  have hpos : 0 < 1 - 4 * t := by linarith
  have h14 : 1 - 4 * t ≠ 0 := ne_of_gt hpos
  let b : ℝ := (1 - 4 * t) / 4
  have hb : 0 < b := by positivity
  let c : ℝ := (μ₁ - μ₂) / (1 - 4 * t)
  have hquad : ∀ z : ℝ,
      gaussianPDFReal (μ₁ - μ₂) 2 z • Real.exp (t * z ^ 2) =
        ((√(4 * π))⁻¹ * Real.exp (t * (μ₁ - μ₂) ^ 2 / (1 - 4 * t))) *
          Real.exp (-b * (z - c) ^ 2) := by
    intro z
    rw [smul_eq_mul, gaussianPDFReal_def]
    push_cast
    have h2 : (2 : ℝ) * π * 2 = 4 * π := by ring
    have h4 : (2 : ℝ) * 2 = 4 := by norm_num
    have hexp_eq :
        -(z - (μ₁ - μ₂)) ^ 2 / 4 + t * z ^ 2 =
          t * (μ₁ - μ₂) ^ 2 / (1 - 4 * t) + -(b * (z - c) ^ 2) := by
      dsimp only [b, c]
      have hnum :
          (-(z - (μ₁ - μ₂)) ^ 2 / 4 + t * z ^ 2) * (4 * (1 - 4 * t)) =
            (t * (μ₁ - μ₂) ^ 2 / (1 - 4 * t) +
              -((1 - 4 * t) / 4 * (z - (μ₁ - μ₂) / (1 - 4 * t)) ^ 2)) * (4 * (1 - 4 * t)) := by
        have h1 : (-(z - (μ₁ - μ₂)) ^ 2 / 4 + t * z ^ 2) * (4 * (1 - 4 * t)) =
            (-(z - (μ₁ - μ₂)) ^ 2 + 4 * t * z ^ 2) * (1 - 4 * t) := by ring
        have h2' :
            (t * (μ₁ - μ₂) ^ 2 / (1 - 4 * t) +
              -((1 - 4 * t) / 4 * (z - (μ₁ - μ₂) / (1 - 4 * t)) ^ 2)) * (4 * (1 - 4 * t)) =
              4 * t * (μ₁ - μ₂) ^ 2 - ((1 - 4 * t) * z - (μ₁ - μ₂)) ^ 2 := by
          calc
            (t * (μ₁ - μ₂) ^ 2 / (1 - 4 * t) +
              -((1 - 4 * t) / 4 * (z - (μ₁ - μ₂) / (1 - 4 * t)) ^ 2)) * (4 * (1 - 4 * t))
              = 4 * t * (μ₁ - μ₂) ^ 2 * ((1 - 4 * t) / (1 - 4 * t)) -
                  ((1 - 4 * t) * z - (1 - 4 * t) * ((μ₁ - μ₂) / (1 - 4 * t))) ^ 2 := by ring
            _ = 4 * t * (μ₁ - μ₂) ^ 2 - ((1 - 4 * t) * z - (μ₁ - μ₂)) ^ 2 := by
                  rw [div_self h14, mul_div_cancel₀ _ h14, mul_one]
        rw [h1, h2']
        ring
      exact mul_right_cancel₀ (mul_ne_zero (by norm_num) h14) hnum
    rw [h2, h4, mul_comm _ (Real.exp (t * z ^ 2)), ← mul_assoc, mul_comm (Real.exp (t * z ^ 2)),
      mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add, add_comm (t * z ^ 2), hexp_eq,
      neg_mul]
  simp_rw [hquad]
  rw [integral_const_mul, integral_sub_right_eq_self (fun z ↦ Real.exp (-b * z ^ 2)) c,
    integral_gaussian b]
  have hsqrt : (√(4 * π))⁻¹ * √(π / b) = (1 - 4 * t) ^ (-(1 : ℝ) / 2) := by
    have h4pi : √(4 * π) = 2 * √π := by
      rw [show (4 : ℝ) * π = 2 ^ 2 * π by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    have hpib : √(π / b) = 2 * √π / √(1 - 4 * t) := by
      dsimp only [b]
      rw [div_div_eq_mul_div, mul_comm π 4, Real.sqrt_div (by positivity),
        show (4 : ℝ) * π = 2 ^ 2 * π by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)]
    rw [h4pi, hpib, Real.rpow_div_two_eq_sqrt _ hpos.le, Real.rpow_neg_one]
    field_simp
  calc
    (√(4 * π))⁻¹ * Real.exp (t * (μ₁ - μ₂) ^ 2 / (1 - 4 * t)) * √(π / b)
      = ((√(4 * π))⁻¹ * √(π / b)) * Real.exp (t * (μ₁ - μ₂) ^ 2 / (1 - 4 * t)) := by ring
    _ = (1 - 4 * t) ^ (-(1 : ℝ) / 2) * Real.exp (t * (μ₁ - μ₂) ^ 2 / (1 - 4 * t)) := by
        rw [hsqrt]

/-- Multivariate Gaussian squared-distance MGF: if $x_1 \sim \mathcal{N}(\mu_1, I_d)$ and
$x_2 \sim \mathcal{N}(\mu_2, I_d)$ are independent in $\mathbb{R}^d$ and $t < 1/4$, then
$$\mathbb{E}[e^{t\|x_1 - x_2\|^2}] = (1 - 4t)^{-d/2}
\exp\!\left(\frac{t\|\mu_1 - \mu_2\|^2}{1 - 4t}\right).$$ -/
theorem mgf_squaredDistance_multivariateGaussian {d : ℕ}
    (μ₁ μ₂ : EuclideanSpace ℝ (Fin d)) (t : ℝ) (ht : t < 1 / 4) :
    mgf (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ ‖p.1 - p.2‖ ^ 2)
      ((multivariateGaussian μ₁ 1).prod (multivariateGaussian μ₂ 1)) t =
      (1 - 4 * t) ^ (-(d : ℝ) / 2) * Real.exp (t * ‖μ₁ - μ₂‖ ^ 2 / (1 - 4 * t)) := by
  have hlaw : ∀ μ : EuclideanSpace ℝ (Fin d),
      multivariateGaussian μ 1 =
        (Measure.pi fun i : Fin d ↦ gaussianReal (μ i) 1).map (WithLp.toLp 2) := by
    intro μ
    have hstd : multivariateGaussian μ (1 : Matrix (Fin d) (Fin d) ℝ) =
        (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x ↦ x + μ) := by
      have hchar : (multivariateGaussian μ (1 : Matrix (Fin d) (Fin d) ℝ)) =
          (multivariateGaussian 0 (1 : Matrix (Fin d) (Fin d) ℝ)).map (fun x ↦ x + μ) := by
        refine Measure.ext_of_charFun ?_
        ext ξ
        rw [charFun_map_add_const, charFun_multivariateGaussian Matrix.PosSemidef.one,
          charFun_multivariateGaussian Matrix.PosSemidef.one]
        simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, ← Complex.exp_add,
          real_inner_comm μ ξ]
        congr 1
        ring
      rw [hchar, multivariateGaussian_zero_one]
    rw [hstd, ← map_pi_eq_stdGaussian, Measure.map_map (by fun_prop) (by fun_prop)]
    have hpi : (Measure.pi fun i : Fin d ↦ gaussianReal (μ i) 1) =
        (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map
          (fun x : Fin d → ℝ ↦ fun i ↦ x i + μ i) := by
      have hcomp : ∀ i : Fin d,
          (gaussianReal 0 1).map (fun x : ℝ ↦ x + μ i) = gaussianReal (μ i) 1 := fun i ↦ by
        rw [gaussianReal_map_add_const, zero_add]
      simp_rw [← hcomp]
      exact (Measure.pi_map_pi fun i ↦ (measurable_id.add_const (μ i)).aemeasurable).symm
    rw [hpi, Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
  let π₁ := Measure.pi fun i : Fin d ↦ gaussianReal (μ₁ i) 1
  let π₂ := Measure.pi fun i : Fin d ↦ gaussianReal (μ₂ i) 1
  have htoLp_meas : Measurable (@WithLp.toLp 2 (Fin d → ℝ)) := by fun_prop
  rw [hlaw μ₁, hlaw μ₂, Measure.map_prod_map π₁ π₂ htoLp_meas htoLp_meas,
    mgf_map (htoLp_meas.prodMap htoLp_meas).aemeasurable (by fun_prop)]
  let zipEquiv : ∀ d : ℕ, ((Fin d → ℝ) × (Fin d → ℝ)) ≃ᵐ (Fin d → ℝ × ℝ) :=
    fun d ↦ (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin d)).symm
  have hzip_mp : ∀ (d : ℕ) (a b : Fin d → ℝ),
      MeasurePreserving (zipEquiv d)
        ((Measure.pi fun i : Fin d ↦ gaussianReal (a i) 1).prod
          (Measure.pi fun i : Fin d ↦ gaussianReal (b i) 1))
        (Measure.pi fun i : Fin d ↦ (gaussianReal (a i) 1).prod (gaussianReal (b i) 1)) := by
    intro d
    induction d with
    | zero =>
      intro a b
      refine ⟨(zipEquiv 0).measurable, ?_⟩
      refine Measure.ext fun s _ ↦ ?_
      have huniv : ∀ (α : Type) [Subsingleton α] [MeasurableSpace α]
          (ν₁ ν₂ : Measure α) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂]
          (t : Set α), ν₁ t = ν₂ t := by
        intro α _ _ ν₁ ν₂ _ _ t
        rcases Set.eq_empty_or_nonempty t with rfl | ⟨x, _⟩
        · simp
        · have ht : t = Set.univ := Set.eq_univ_of_forall fun y ↦ by
            rw [Subsingleton.elim y x]; assumption
          rw [ht, measure_univ, measure_univ]
      exact huniv (Fin 0 → ℝ × ℝ) _ _ s
    | succ n ih =>
      intro a b
      let sR := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      let sP := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ × ℝ) 0
      have hsR₁ := measurePreserving_piFinSuccAbove
        (fun i : Fin (n + 1) ↦ gaussianReal (a i) 1) 0
      have hsR₂ := measurePreserving_piFinSuccAbove
        (fun i : Fin (n + 1) ↦ gaussianReal (b i) 1) 0
      have hsP := measurePreserving_piFinSuccAbove
        (fun i : Fin (n + 1) ↦ (gaussianReal (a i) 1).prod (gaussianReal (b i) 1)) 0
      have hih := ih (fun j : Fin n ↦ a j.succ) (fun j : Fin n ↦ b j.succ)
      have hcomm : (sP : (Fin (n + 1) → ℝ × ℝ) → (ℝ × ℝ) × (Fin n → ℝ × ℝ)) ∘ zipEquiv (n + 1) =
          (fun u : (ℝ × (Fin n → ℝ)) × (ℝ × (Fin n → ℝ)) ↦
            ((u.1.1, u.2.1), zipEquiv n (u.1.2, u.2.2))) ∘ Prod.map sR sR := by
        ext q <;> rfl
      have hmid :
          MeasurePreserving
            (fun u : (ℝ × (Fin n → ℝ)) × (ℝ × (Fin n → ℝ)) ↦
              ((u.1.1, u.2.1), zipEquiv n (u.1.2, u.2.2)))
            (((gaussianReal (a 0) 1).prod
                (Measure.pi fun j : Fin n ↦ gaussianReal (a j.succ) 1)).prod
              ((gaussianReal (b 0) 1).prod
                (Measure.pi fun j : Fin n ↦ gaussianReal (b j.succ) 1)))
            (((gaussianReal (a 0) 1).prod (gaussianReal (b 0) 1)).prod
              (Measure.pi fun j : Fin n ↦
                (gaussianReal (a j.succ) 1).prod (gaussianReal (b j.succ) 1))) := by
        have hswap :
            MeasurePreserving
              (fun u : (ℝ × (Fin n → ℝ)) × (ℝ × (Fin n → ℝ)) ↦
                ((u.1.1, u.2.1), (u.1.2, u.2.2)))
              (((gaussianReal (a 0) 1).prod
                  (Measure.pi fun j : Fin n ↦ gaussianReal (a j.succ) 1)).prod
                ((gaussianReal (b 0) 1).prod
                  (Measure.pi fun j : Fin n ↦ gaussianReal (b j.succ) 1)))
              (((gaussianReal (a 0) 1).prod (gaussianReal (b 0) 1)).prod
                ((Measure.pi fun j : Fin n ↦ gaussianReal (a j.succ) 1).prod
                  (Measure.pi fun j : Fin n ↦ gaussianReal (b j.succ) 1))) := by
          refine ⟨by fun_prop, ?_⟩
          refine Measure.ext_prod fun {A B} hA hB ↦ ?_
          rw [Measure.map_apply (by fun_prop) (hA.prod hB), Measure.prod_prod]
          let μA := gaussianReal (a 0) 1
          let μB := Measure.pi fun j : Fin n ↦ gaussianReal (a j.succ) 1
          let νA := gaussianReal (b 0) 1
          let νB := Measure.pi fun j : Fin n ↦ gaussianReal (b j.succ) 1
          have hpre :
              (fun u : (ℝ × (Fin n → ℝ)) × (ℝ × (Fin n → ℝ)) ↦
                ((u.1.1, u.2.1), (u.1.2, u.2.2))) ⁻¹' (A ×ˢ B) =
                {u | (u.1.1, u.2.1) ∈ A ∧ (u.1.2, u.2.2) ∈ B} := rfl
          have hmeas_pre : MeasurableSet
              {u : (ℝ × (Fin n → ℝ)) × (ℝ × (Fin n → ℝ)) |
                (u.1.1, u.2.1) ∈ A ∧ (u.1.2, u.2.2) ∈ B} :=
            ((by fun_prop : Measurable
              fun u : (ℝ × (Fin n → ℝ)) × (ℝ × (Fin n → ℝ)) ↦ (u.1.1, u.2.1)) hA).inter
            ((by fun_prop : Measurable
              fun u : (ℝ × (Fin n → ℝ)) × (ℝ × (Fin n → ℝ)) ↦ (u.1.2, u.2.2)) hB)
          rw [hpre, Measure.prod_apply hmeas_pre]
          have hinner : ∀ x : ℝ × (Fin n → ℝ),
              (νA.prod νB) (Prod.mk x ⁻¹'
                {u | (u.1.1, u.2.1) ∈ A ∧ (u.1.2, u.2.2) ∈ B}) =
                νA (Prod.mk x.1 ⁻¹' A) * νB (Prod.mk x.2 ⁻¹' B) := by
            intro x
            have hslice : Prod.mk x ⁻¹' {u | (u.1.1, u.2.1) ∈ A ∧ (u.1.2, u.2.2) ∈ B} =
                (Prod.mk x.1 ⁻¹' A) ×ˢ (Prod.mk x.2 ⁻¹' B) := rfl
            rw [hslice, Measure.prod_prod]
          have houter1 :
              ∫⁻ x : ℝ × (Fin n → ℝ),
                (νA.prod νB) (Prod.mk x ⁻¹'
                  {u | (u.1.1, u.2.1) ∈ A ∧ (u.1.2, u.2.2) ∈ B}) ∂(μA.prod μB) =
                ∫⁻ x : ℝ × (Fin n → ℝ),
                  νA (Prod.mk x.1 ⁻¹' A) * νB (Prod.mk x.2 ⁻¹' B) ∂(μA.prod μB) :=
            lintegral_congr hinner
          rw [houter1]
          have hmeas_A : Measurable fun x₁ : ℝ ↦ νA (Prod.mk x₁ ⁻¹' A) :=
            measurable_measure_prodMk_left hA
          have hmeas_B : Measurable fun x₂ : Fin n → ℝ ↦ νB (Prod.mk x₂ ⁻¹' B) :=
            measurable_measure_prodMk_left hB
          rw [lintegral_prod
            (fun x : ℝ × (Fin n → ℝ) ↦ νA (Prod.mk x.1 ⁻¹' A) * νB (Prod.mk x.2 ⁻¹' B))
            (hmeas_A.comp measurable_fst |>.mul
              (hmeas_B.comp measurable_snd)).aemeasurable]
          have hinner2 : ∀ x₁ : ℝ,
              ∫⁻ x₂ : Fin n → ℝ, νA (Prod.mk x₁ ⁻¹' A) * νB (Prod.mk x₂ ⁻¹' B) ∂μB =
                νA (Prod.mk x₁ ⁻¹' A) * ∫⁻ x₂ : Fin n → ℝ, νB (Prod.mk x₂ ⁻¹' B) ∂μB :=
            fun x₁ ↦ lintegral_const_mul _ hmeas_B
          have houter2 :
              ∫⁻ x₁ : ℝ, ∫⁻ x₂ : Fin n → ℝ, νA (Prod.mk x₁ ⁻¹' A) * νB (Prod.mk x₂ ⁻¹' B) ∂μB ∂μA =
                ∫⁻ x₁ : ℝ,
                  νA (Prod.mk x₁ ⁻¹' A) * ∫⁻ x₂ : Fin n → ℝ, νB (Prod.mk x₂ ⁻¹' B) ∂μB ∂μA :=
            lintegral_congr hinner2
          rw [houter2, lintegral_mul_const _ hmeas_A, Measure.prod_apply hA, Measure.prod_apply hB]
        exact ((MeasurePreserving.id _).prod hih).comp hswap
      have htot : MeasurePreserving (sP ∘ zipEquiv (n + 1))
          ((Measure.pi fun i : Fin (n + 1) ↦ gaussianReal (a i) 1).prod
            (Measure.pi fun i : Fin (n + 1) ↦ gaussianReal (b i) 1))
          (((gaussianReal (a 0) 1).prod (gaussianReal (b 0) 1)).prod
            (Measure.pi fun j : Fin n ↦
              (gaussianReal (a j.succ) 1).prod (gaussianReal (b j.succ) 1))) := by
        rw [hcomm]
        exact hmid.comp (hsR₁.prod hsR₂)
      have hinv : MeasurePreserving (sP.symm ∘ (sP ∘ zipEquiv (n + 1)))
          ((Measure.pi fun i : Fin (n + 1) ↦ gaussianReal (a i) 1).prod
            (Measure.pi fun i : Fin (n + 1) ↦ gaussianReal (b i) 1))
          (Measure.pi fun i : Fin (n + 1) ↦
            (gaussianReal (a i) 1).prod (gaussianReal (b i) 1)) :=
        hsP.symm.comp htot
      simpa [Function.comp_def] using hinv
  have hmp_d := hzip_mp d (fun i ↦ μ₁ i) (fun i ↦ μ₂ i)
  rw [mgf]
  have hint_zip :
      ∫ q : (Fin d → ℝ) × (Fin d → ℝ),
        ((fun ω : (Fin d → ℝ) × (Fin d → ℝ) ↦
          Real.exp (t * ((fun p ↦ ‖p.1 - p.2‖ ^ 2) ∘
            Prod.map (@WithLp.toLp 2 (Fin d → ℝ)) (@WithLp.toLp 2 (Fin d → ℝ))) ω)) q)
        ∂(π₁.prod π₂) =
        ∫ z : Fin d → ℝ × ℝ, ∏ i : Fin d, Real.exp (t * ((z i).1 - (z i).2) ^ 2)
          ∂(Measure.pi fun i : Fin d ↦ (gaussianReal (μ₁ i) 1).prod (gaussianReal (μ₂ i) 1)) := by
    have hcomp2 :
        (fun ω : (Fin d → ℝ) × (Fin d → ℝ) ↦
          Real.exp (t * ((fun p ↦ ‖p.1 - p.2‖ ^ 2) ∘
            Prod.map (@WithLp.toLp 2 (Fin d → ℝ)) (@WithLp.toLp 2 (Fin d → ℝ))) ω)) =
          (fun z : Fin d → ℝ × ℝ ↦
            ∏ i : Fin d, Real.exp (t * ((z i).1 - (z i).2) ^ 2)) ∘ zipEquiv d := by
      ext q
      rw [Function.comp_apply, Function.comp_apply, Prod.map_apply, EuclideanSpace.norm_sq_eq,
        Finset.mul_sum, Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have hzip_i : zipEquiv d q i = (q.1 i, q.2 i) := rfl
      simp [hzip_i, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [hcomp2]
    exact hmp_d.integral_comp (zipEquiv d).measurableEmbedding
      (fun z : Fin d → ℝ × ℝ ↦ ∏ i : Fin d, Real.exp (t * ((z i).1 - (z i).2) ^ 2))
  rw [hint_zip, integral_fintype_prod_eq_prod
    (fun (_ : Fin d) (p : ℝ × ℝ) ↦ Real.exp (t * (p.1 - p.2) ^ 2))]
  have hcoord_mgf : ∀ i : Fin d,
      (∫ p : ℝ × ℝ, Real.exp (t * (p.1 - p.2) ^ 2)
        ∂((gaussianReal (μ₁ i) 1).prod (gaussianReal (μ₂ i) 1))) =
        (1 - 4 * t) ^ (-(1 : ℝ) / 2) * Real.exp (t * (μ₁ i - μ₂ i) ^ 2 / (1 - 4 * t)) := by
    intro i
    have h := mgf_sub_sq_gaussianReal (μ₁ i) (μ₂ i) t ht
    rw [mgf] at h
    exact h
  simp_rw [hcoord_mgf, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← Real.exp_sum]
  have hpos : 0 ≤ 1 - 4 * t := by linarith
  rw [← Real.rpow_natCast ((1 - 4 * t) ^ (-(1 : ℝ) / 2)) d, ← Real.rpow_mul hpos]
  congr 1
  · congr 1
    ring
  · congr 1
    rw [← Finset.sum_div, ← Finset.mul_sum, EuclideanSpace.norm_sq_eq]
    simp [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

private lemma integrable_and_integral_finset_sum_measure {α : Type*} [MeasurableSpace α]
    {ι : Type*} (s : Finset ι) (ν : ι → Measure α) (f : α → ℝ)
    (hf : ∀ i ∈ s, Integrable f (ν i)) :
    Integrable f (∑ i ∈ s, ν i) ∧ ∫ x, f x ∂(∑ i ∈ s, ν i) = ∑ i ∈ s, ∫ x, f x ∂(ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [integrable_zero_measure]
  | insert a s ha ih =>
    have hfa : Integrable f (ν a) := hf a (Finset.mem_insert_self a s)
    obtain ⟨hfs, hints⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact ⟨hfa.add_measure hfs, (integral_add_measure hfa hfs).trans (by rw [hints])⟩

private lemma isFiniteMeasure_smul_nnreal {α : Type*} [MeasurableSpace α]
    (c : ℝ≥0) (ν : Measure α) [IsFiniteMeasure ν] :
    IsFiniteMeasure ((c : ℝ≥0∞) • ν) :=
  ⟨by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top (measure_lt_top ν _)⟩

private lemma isFiniteMeasure_finset_sum_smul {α : Type*} [MeasurableSpace α]
    {ι : Type*} (s : Finset ι) (c : ι → ℝ≥0) (ν : ι → Measure α)
    [∀ i, IsProbabilityMeasure (ν i)] :
    IsFiniteMeasure (∑ i ∈ s, (c i : ℝ≥0∞) • ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 := isFiniteMeasure_smul_nnreal (c a) (ν a)
    exact ⟨by simp⟩

/-- Mixture squared-difference MGF: for a standard normal mixture
$\mu = \sum_{i=0}^{k-1} p_i \mathcal{N}(m_i, I_d)$ and $t < 1/4$,
$$\mathrm{mgf}\ \mathrm{id}\ (\mathrm{squaredDistanceLaw}\ \mu)\ t =
(1 - 4t)^{-d/2} \sum_{i, j} p_i p_j \exp\!\left(\frac{t \|m_i - m_j\|^2}{1 - 4t}\right).$$ -/
theorem mgf_squaredDistanceLaw_gaussianMixture {k d : ℕ}
    (p : StdSimplex ℝ≥0 (Fin k)) (m : Fin k → EuclideanSpace ℝ (Fin d))
    (t : ℝ) (ht : t < 1 / 4) :
    mgf id (squaredDistanceLaw
      (TauCeti.Probability.multivariateGaussianMixtureMeasure p m (fun _ ↦ 1))) t =
      (1 - 4 * t) ^ (-(d : ℝ) / 2) *
        ∑ i : Fin k, ∑ j : Fin k,
          (p.weights i : ℝ) * (p.weights j : ℝ) *
            Real.exp (t * ‖m i - m j‖ ^ 2 / (1 - 4 * t)) := by
  let μ := TauCeti.Probability.multivariateGaussianMixtureMeasure p m (fun _ ↦ 1)
  rw [squaredDistanceLaw_def, mgf_id_map (by fun_prop), mgf]
  let distSq : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ :=
    fun q ↦ ‖q.1 - q.2‖ ^ 2
  have hf_int : ∀ i j : Fin k,
      Integrable (fun q ↦ Real.exp (t * distSq q))
        ((multivariateGaussian (m i) 1).prod (multivariateGaussian (m j) 1)) := by
    intro i j
    have hmgf_pos : 0 < mgf distSq
        ((multivariateGaussian (m i) 1).prod (multivariateGaussian (m j) 1)) t := by
      rw [mgf_squaredDistance_multivariateGaussian (m i) (m j) t ht]
      have hpos : 0 < 1 - 4 * t := by linarith
      exact mul_pos (Real.rpow_pos_of_pos hpos _) (Real.exp_pos _)
    exact (mgf_pos_iff (X := distSq) (t := t)).mp hmgf_pos
  have hsmul_prod : ∀ (c : ℝ≥0∞) (ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin d)))
      [SigmaFinite ν₂], (c • ν₁).prod ν₂ = c • (ν₁.prod ν₂) := by
    intro c ν₁ ν₂ _
    ext s hs
    simp [Measure.prod_apply hs, lintegral_smul_measure]
  have hprod_smul : ∀ (c : ℝ≥0∞) (ν₁ ν₂ : Measure (EuclideanSpace ℝ (Fin d)))
      [SigmaFinite ν₂], ν₁.prod (c • ν₂) = c • (ν₁.prod ν₂) := by
    intro c ν₁ ν₂ _
    ext s hs
    rw [Measure.prod_apply hs, smul_apply, Measure.prod_apply hs, smul_eq_mul]
    exact lintegral_const_mul c (measurable_measure_prodMk_left hs)
  have hprod_eq : μ.prod μ =
      ∑ i : Fin k, ∑ j : Fin k,
        ((p.weights i : ℝ≥0∞) * (p.weights j : ℝ≥0∞)) •
          ((multivariateGaussian (m i) 1).prod (multivariateGaussian (m j) 1)) := by
    have hμ_def : μ = ∑ i : Fin k, (p.weights i : ℝ≥0∞) • multivariateGaussian (m i) 1 :=
      TauCeti.Probability.multivariateGaussianMixtureMeasure_def p m (fun _ ↦ 1)
    have hleft : ∀ (s : Finset (Fin k)) (η : Measure (EuclideanSpace ℝ (Fin d)))
        [IsFiniteMeasure η],
        (∑ i ∈ s, (p.weights i : ℝ≥0∞) • multivariateGaussian (m i) 1).prod η =
          ∑ i ∈ s, (p.weights i : ℝ≥0∞) • ((multivariateGaussian (m i) 1).prod η) := by
      intro s η _
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hfin_s :=
          isFiniteMeasure_finset_sum_smul s p.weights (fun i ↦ multivariateGaussian (m i) 1)
        have hfin_a := isFiniteMeasure_smul_nnreal (p.weights a) (multivariateGaussian (m a) 1)
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.add_prod, hsmul_prod, ih]
    have hright : ∀ (s : Finset (Fin k)) (η : Measure (EuclideanSpace ℝ (Fin d)))
        [IsFiniteMeasure η],
        η.prod (∑ j ∈ s, (p.weights j : ℝ≥0∞) • multivariateGaussian (m j) 1) =
          ∑ j ∈ s, (p.weights j : ℝ≥0∞) • (η.prod (multivariateGaussian (m j) 1)) := by
      intro s η _
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hfin_s :=
          isFiniteMeasure_finset_sum_smul s p.weights (fun j ↦ multivariateGaussian (m j) 1)
        have hfin_a := isFiniteMeasure_smul_nnreal (p.weights a) (multivariateGaussian (m a) 1)
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Measure.prod_add, hprod_smul, ih]
    have hfin_μ := isFiniteMeasure_finset_sum_smul Finset.univ p.weights
      (fun i ↦ multivariateGaussian (m i) 1)
    rw [hμ_def, hleft]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hright]
    simp_rw [Finset.smul_sum, smul_smul]
  have hinner_int : ∀ i : Fin k,
      Integrable (fun q ↦ Real.exp (t * distSq q))
        (∑ j : Fin k, ((p.weights i : ℝ≥0∞) * (p.weights j : ℝ≥0∞)) •
          ((multivariateGaussian (m i) 1).prod (multivariateGaussian (m j) 1))) ∧
      ∫ q, Real.exp (t * distSq q)
        ∂(∑ j : Fin k, ((p.weights i : ℝ≥0∞) * (p.weights j : ℝ≥0∞)) •
          ((multivariateGaussian (m i) 1).prod (multivariateGaussian (m j) 1))) =
        ∑ j : Fin k, ∫ q, Real.exp (t * distSq q)
          ∂(((p.weights i : ℝ≥0∞) * (p.weights j : ℝ≥0∞)) •
            ((multivariateGaussian (m i) 1).prod (multivariateGaussian (m j) 1))) := by
    intro i
    exact integrable_and_integral_finset_sum_measure Finset.univ _ _ fun j _ ↦
      (hf_int i j).smul_measure (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)
  have houter := integrable_and_integral_finset_sum_measure Finset.univ
    (fun i : Fin k ↦ ∑ j : Fin k, ((p.weights i : ℝ≥0∞) * (p.weights j : ℝ≥0∞)) •
      ((multivariateGaussian (m i) 1).prod (multivariateGaussian (m j) 1)))
    (fun q ↦ Real.exp (t * distSq q))
    (fun i _ ↦ (hinner_int i).1)
  rw [hprod_eq, houter.2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(hinner_int i).2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_smul_measure, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal,
    smul_eq_mul]
  have h := mgf_squaredDistance_multivariateGaussian (m i) (m j) t ht
  rw [mgf] at h
  rw [h]
  ring

private lemma iteratedDeriv_sum_exp_zero {ι : Type*} [Fintype ι] (w c : ι → ℝ) (n : ℕ) :
    iteratedDeriv n (fun u : ℝ ↦ ∑ i : ι, w i * Real.exp (c i * u)) 0 =
      ∑ i : ι, w i * c i ^ n := by
  have hfun : (fun u : ℝ ↦ ∑ i : ι, w i * Real.exp (c i * u)) =
      ∑ i : ι, fun u : ℝ ↦ w i * Real.exp (c i * u) := by
    ext u
    simp
  have hsmooth : ∀ i ∈ (Finset.univ : Finset ι),
      ContDiffAt ℝ n (fun u : ℝ ↦ w i * Real.exp (c i * u)) 0 := fun i _ ↦
    (contDiff_const.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))).contDiffAt
  rw [hfun, iteratedDeriv_sum hsmooth]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul]
  simp [mul_comm (c i ^ n)]

/-- Power-sum extraction from equal squared-distance laws: if two standard normal mixtures
with simplex weights `p, p'` and means `m, m'` induce the same `squaredDistanceLaw`, then
$$\sum_{i, j} p_i p_j \|m_i - m_j\|^{2n} = \sum_{i, j} p'_i p'_j \|m'_i - m'_j\|^{2n}$$
for every $n \in \mathbb{N}$. -/
theorem sum_mul_norm_sq_pow_eq_of_squaredDistanceLaw_eq {k d : ℕ}
    {p p' : StdSimplex ℝ≥0 (Fin k)} {m m' : Fin k → EuclideanSpace ℝ (Fin d)}
    (hlaw : squaredDistanceLaw
      (TauCeti.Probability.multivariateGaussianMixtureMeasure p m (fun _ ↦ 1)) =
      squaredDistanceLaw
        (TauCeti.Probability.multivariateGaussianMixtureMeasure p' m' (fun _ ↦ 1)))
    (n : ℕ) :
    ∑ i : Fin k, ∑ j : Fin k, (p.weights i : ℝ) * (p.weights j : ℝ) * (‖m i - m j‖ ^ 2) ^ n =
      ∑ i : Fin k, ∑ j : Fin k,
        (p'.weights i : ℝ) * (p'.weights j : ℝ) * (‖m' i - m' j‖ ^ 2) ^ n := by
  let F : ℝ → ℝ := fun u ↦ ∑ ij : Fin k × Fin k,
    (p.weights ij.1 : ℝ) * (p.weights ij.2 : ℝ) * Real.exp (‖m ij.1 - m ij.2‖ ^ 2 * u)
  let F' : ℝ → ℝ := fun u ↦ ∑ ij : Fin k × Fin k,
    (p'.weights ij.1 : ℝ) * (p'.weights ij.2 : ℝ) * Real.exp (‖m' ij.1 - m' ij.2‖ ^ 2 * u)
  have heq_nhds : F =ᶠ[nhds (0 : ℝ)] F' := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 8)] with u hu
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hu
    have h4u : 0 < 1 + 4 * u := by linarith
    have h4u_ne : 1 + 4 * u ≠ 0 := ne_of_gt h4u
    let t : ℝ := u / (1 + 4 * u)
    have ht : t < 1 / 4 := by
      dsimp only [t]
      rw [div_lt_div_iff₀ h4u (by norm_num : (0 : ℝ) < 4)]
      linarith
    have h14t : 1 - 4 * t = (1 + 4 * u)⁻¹ := by
      dsimp only [t]
      field_simp
      ring
    have ht_div : t / (1 - 4 * t) = u := by
      rw [h14t]
      dsimp only [t]
      rw [div_inv_eq_mul, div_mul_cancel₀ _ h4u_ne]
    have hmgf := congrArg (fun ν ↦ mgf id ν t) hlaw
    rw [mgf_squaredDistanceLaw_gaussianMixture p m t ht,
      mgf_squaredDistanceLaw_gaussianMixture p' m' t ht] at hmgf
    have hpre_ne : (1 - 4 * t) ^ (-(d : ℝ) / 2) ≠ 0 := by
      rw [h14t]
      exact (Real.rpow_pos_of_pos (inv_pos.mpr h4u) _).ne'
    have hsum_eq := mul_left_cancel₀ hpre_ne hmgf
    have hrewrite : ∀ (q : StdSimplex ℝ≥0 (Fin k)) (μ₀ : Fin k → EuclideanSpace ℝ (Fin d)),
        (∑ i : Fin k, ∑ j : Fin k,
          (q.weights i : ℝ) * (q.weights j : ℝ) *
            Real.exp (t * ‖μ₀ i - μ₀ j‖ ^ 2 / (1 - 4 * t))) =
          ∑ ij : Fin k × Fin k,
            (q.weights ij.1 : ℝ) * (q.weights ij.2 : ℝ) *
              Real.exp (‖μ₀ ij.1 - μ₀ ij.2‖ ^ 2 * u) := by
      intro q μ₀
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hexp : t * ‖μ₀ i - μ₀ j‖ ^ 2 / (1 - 4 * t) = ‖μ₀ i - μ₀ j‖ ^ 2 * u := by
        calc
          t * ‖μ₀ i - μ₀ j‖ ^ 2 / (1 - 4 * t) = (t / (1 - 4 * t)) * ‖μ₀ i - μ₀ j‖ ^ 2 := by ring
          _ = u * ‖μ₀ i - μ₀ j‖ ^ 2 := by rw [ht_div]
          _ = ‖μ₀ i - μ₀ j‖ ^ 2 * u := mul_comm _ _
      rw [hexp]
    dsimp only [F, F']
    rw [← hrewrite p m, ← hrewrite p' m', hsum_eq]
  have hderiv : iteratedDeriv n F 0 = iteratedDeriv n F' 0 :=
    heq_nhds.iteratedDeriv_eq n
  rw [iteratedDeriv_sum_exp_zero, iteratedDeriv_sum_exp_zero,
    Fintype.sum_prod_type, Fintype.sum_prod_type] at hderiv
  exact hderiv

end MomentGeneratingFunction

end Papers.arxiv_2111_10834
