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

public import Papers.arxiv_2112_09959.QuantileRiskCoeffs

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Variance
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Quantile
import TauCeti.Probability.Distributions.Uniform.Basic
import TauCeti.Probability.Distributions.Uniform.Quantile
import TauCeti.Probability.Quantile.Map

/-!
# Closed-Form Standard Risk Coefficients for CVaR and Mean–Standard Deviation

Formalization of Section 4.3 (`sec:standard-risk`) Proposition 8 (`proposition:CVaR`,
`arxiv.tex:724–733, 2019–2021`) and Proposition 9 (`proposition:meanstd`, `arxiv.tex:741–744,
2024–2026`), together with concrete instantiations of Theorem 5 (`theorem:meanstd`,
`arxiv.tex:640–648, 1879–1950`) and Proposition 5 (`prop:alpha:positive`, `arxiv.tex:652–655,
1953–1962`) of Nguyen, Shafiee, Filipović, and Kuhn, *"Mean-Covariance Robust Risk Measurement"*
(`arXiv:2112.09959v3`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source correspondence

- `proposition:CVaR` (`arxiv.tex:724–733, 2019–2021`): `intrinsicStandardRiskCoeff_cvar_*`,
  `standardRiskCoeff_cvar_*` for `M2`, symmetric, symmetric linear unimodal, and Gaussian laws.
- `prop:alpha:positive` (`arxiv.tex:652–655, 1953–1962`):
  `standardRiskCoeff_nonneg_cvar_of_structural`.
- `proposition:meanstd` (`arxiv.tex:741–744, 2024–2026`): `intrinsicStandardRiskCoeff_meanStd`,
  `standardRiskCoeff_meanStd`.
- `theorem:meanstd` (`arxiv.tex:640–648, 1879–1950`): `worstCaseRisk_linear_gelbrich_cvar_M2`,
  `worstCaseRisk_linear_gelbrich_cvar_symmetricLinearUnimodal`,
  `worstCaseRisk_linear_wasserstein_generated_cvar`, `worstCaseRisk_linear_gelbrich_meanStd`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Set Filter Topology
open scoped ENNReal InnerProductSpace MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2112_09959

/-! ### 1. Standardized 1D Embeddings, Projections, and Extremal Laws -/

section StandardizedOneDimTools

variable {n : ℕ}

private lemma neZero_of_inner_pos {S₀ : Matrix (Fin n) (Fin n) ℝ}
    {w : EuclideanSpace ℝ (Fin n)} (hw : 0 < ⟪w, S₀.toEuclideanLin w⟫) : NeZero n :=
  ⟨fun hn ↦ by subst hn; rw [Subsingleton.elim w 0, inner_zero_left] at hw; exact lt_irrefl 0 hw⟩

private def unitBasisE0 [NeZero n] : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single 0 1

private lemma inner_unitBasisE0_self [NeZero n] : ⟪(unitBasisE0 (n := n)), unitBasisE0⟫ = 1 := by
  rw [real_inner_self_eq_norm_sq]; simp [unitBasisE0]

private lemma inner_unitBasisE0_smul [NeZero n] (t : ℝ) :
    ⟪(unitBasisE0 (n := n)), t • unitBasisE0⟫ = t := by
  rw [inner_smul_right, inner_unitBasisE0_self, mul_one]

private def embedE0 [NeZero n] (ν : Measure ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  ν.map (fun t : ℝ ↦ t • unitBasisE0)

private lemma embedE0_mem_M2 [NeZero n] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_lp : MemLp (id : ℝ → ℝ) 2 ν) : embedE0 (n := n) ν ∈ M2 n := by
  let L := (ContinuousLinearMap.id ℝ ℝ).smulRight (unitBasisE0 (n := n))
  refine ⟨isProb_map_meas_of_prob (by fun_prop), ?_⟩
  rw [embedE0, memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop),
    show (fun t : ℝ ↦ t • unitBasisE0 (n := n)) = L by ext t i; simp [L]]
  exact L.comp_memLp' hν_lp

private lemma embedE0_map_inner [NeZero n] (ν : Measure ℝ) :
    (embedE0 (n := n) ν).map (fun x ↦ ⟪unitBasisE0, x⟫) = ν := by
  rw [embedE0, Measure.map_map (by fun_prop) (by fun_prop), show (fun x ↦ ⟪unitBasisE0, x⟫) ∘
    (fun t : ℝ ↦ t • unitBasisE0 (n := n)) = id by ext t; exact inner_unitBasisE0_smul t,
    Measure.map_id]

private lemma embedE0_covMatrix_ne_zero [NeZero n] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_lp : MemLp (id : ℝ → ℝ) 2 ν) (hm : ∫ t, t ∂ν = 0) (hs : ∫ t, t ^ 2 ∂ν = 1) :
    TauCeti.covMatrix (embedE0 (n := n) ν) ≠ 0 := by
  have hmean : ∫ x, x ∂embedE0 (n := n) ν = 0 := by
    change ∫ x, id x ∂(embedE0 (n := n) ν) = 0
    rw [embedE0, integral_map (by fun_prop) continuous_id.aestronglyMeasurable]
    simp only [id_eq, integral_smul_const, hm, zero_smul]
  intro h0; have h1 := integral_inner_sub_sq_eq_of_mem_M2 (embedE0_mem_M2 (n := n) hν_lp)
    unitBasisE0
  simp only [hmean, h0, sub_zero, map_zero, LinearMap.zero_apply, inner_zero_right] at h1
  rw [embedE0, integral_map (by fun_prop) (by fun_prop)] at h1
  simp only [inner_unitBasisE0_smul, hs] at h1; norm_num at h1

private lemma embedE0_isSymmetricDist [NeZero n] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_lp : MemLp (id : ℝ → ℝ) 2 ν) (hsym : ν.map Neg.neg = ν) :
    IsSymmetricDist (embedE0 (n := n) ν) := by
  refine ⟨embedE0_mem_M2 (n := n) hν_lp, 0, ?_⟩; simp only [sub_zero, zero_sub, Measure.map_id']
  rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ -x) = Neg.neg from rfl, embedE0,
    Measure.map_map measurable_neg (by fun_prop), show (Neg.neg ∘ fun t : ℝ ↦
      t • unitBasisE0 (n := n)) = (fun t : ℝ ↦ t • unitBasisE0) ∘ Neg.neg by ext t; simp,
    ← Measure.map_map (by fun_prop) measurable_neg, hsym]

private lemma cdf_dirac_apply (a x : ℝ) : cdf (Measure.dirac a) x = if a ≤ x then 1 else 0 := by
  rw [cdf_eq_real, Measure.real, Measure.dirac_apply' _ measurableSet_Iic]; split_ifs <;> simp [*]

private lemma cdf_dirac_zero_convex_concave :
    ConvexOn ℝ (Set.Iic 0) (cdf (Measure.dirac (0 : ℝ))) ∧
      ConcaveOn ℝ (Set.Ici 0) (cdf (Measure.dirac (0 : ℝ))) := by
  refine ⟨⟨convex_Iic 0, fun x hx y hy a b ha hb _ ↦ ?_⟩, (concaveOn_const 1 (convex_Ici 0)).congr
    fun x hx ↦ by rw [cdf_dirac_apply, ite_eq_left_iff.mpr fun h ↦ absurd (by exact hx) h]⟩
  simp only [smul_eq_mul, cdf_dirac_apply]; by_cases hxy : 0 ≤ a * x + b * y
  · have := mul_nonpos_of_nonneg_of_nonpos ha hx; have := mul_nonpos_of_nonneg_of_nonpos hb hy
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hxy h]
    rcases mul_eq_zero.mp (by linarith : a * x = 0) with rfl | rfl <;>
      rcases mul_eq_zero.mp (by linarith : b * y = 0) with rfl | rfl <;> simp_all
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hxy]; split_ifs <;> positivity

private lemma embedE0_mem_symmUnimodal [NeZero n] {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_lp : MemLp (id : ℝ → ℝ) 2 ν) (hsym : ν.map Neg.neg = ν)
    (hconv : ConvexOn ℝ (Set.Iic 0) (cdf ν)) (hconc : ConcaveOn ℝ (Set.Ici 0) (cdf ν)) :
    embedE0 (n := n) ν ∈
      {Q : Measure (EuclideanSpace ℝ (Fin n)) | IsSymmetricLinearUnimodal Q} := by
  rw [Set.mem_ofPred_eq, isSymmetricLinearUnimodal_iff, isLinearUnimodal_iff]
  refine ⟨embedE0_isSymmetricDist hν_lp hsym, embedE0_mem_M2 (n := n) hν_lp, 0, fun w ↦ ?_⟩
  simp only [inner_zero_right]; set c : ℝ := ⟪w, unitBasisE0⟫
  rw [embedE0, Measure.map_map (by fun_prop) (by fun_prop), show (fun x ↦ ⟪w, x⟫) ∘
    (fun t : ℝ ↦ t • unitBasisE0 (n := n)) = fun t ↦ c * t by
      ext t; simp [c, inner_smul_right, mul_comm]]
  have hpos {d : ℝ} (hd : 0 < d) : ConvexOn ℝ (Set.Iic 0) (cdf (ν.map (fun t : ℝ ↦ d * t))) ∧
      ConcaveOn ℝ (Set.Ici 0) (cdf (ν.map (fun t : ℝ ↦ d * t))) := by
    have hcdf (t : ℝ) : cdf (ν.map (fun x ↦ d * x)) t = cdf ν (t / d) := by
      have _ := isProb_map_meas_of_prob (μ := ν) (by fun_prop : Measurable fun x ↦ d * x)
      rw [cdf_eq_real, cdf_eq_real, Measure.real, Measure.real, Measure.map_apply (by fun_prop)
        measurableSet_Iic]; congr 2; ext y; simp [(le_div_iff₀' hd).symm]
    refine ⟨⟨convex_Iic 0, fun x hx y hy a b ha hb hab ↦ ?_⟩, ⟨convex_Ici 0, fun x hx y hy a b
      ha hb hab ↦ ?_⟩⟩ <;> simp only [smul_eq_mul, hcdf] <;>
      rw [show (a * x + b * y) / d = a * (x / d) + b * (y / d) by ring]
    · exact hconv.2 (div_nonpos_of_nonpos_of_nonneg hx hd.le)
        (div_nonpos_of_nonpos_of_nonneg hy hd.le) ha hb hab
    · exact hconc.2 (div_nonneg hx hd.le) (div_nonneg hy hd.le) ha hb hab
  rcases lt_trichotomy c 0 with hc | hc0 | hc
  · rw [show ν.map (fun t : ℝ ↦ c * t) = ν.map (fun t : ℝ ↦ (-c) * t) by
      conv_lhs => rw [← hsym]
      rw [Measure.map_map (by fun_prop) measurable_neg]; congr 1; ext t; change c * (-t) = _; ring]
    exact hpos (neg_pos.mpr hc)
  · rw [show (fun t : ℝ ↦ c * t) = fun _ ↦ (0 : ℝ) by ext t; simp [hc0],
      Measure.map_const, measure_univ, one_smul]; exact cdf_dirac_zero_convex_concave
  · exact hpos hc

private lemma mem_M2_proj_moments {Q : Measure (EuclideanSpace ℝ (Fin n))} (hQ : Q ∈ M2 n)
    (v : EuclideanSpace ℝ (Fin n)) (hm : ∫ x, ⟪v, x⟫ ∂Q = 0) (hs : ∫ x, ⟪v, x⟫ ^ 2 ∂Q = 1) :
    let ν := Q.map (fun x ↦ ⟪v, x⟫)
    IsProbabilityMeasure ν ∧ MemLp (id : ℝ → ℝ) 2 ν ∧ ∫ t, t ∂ν = 0 ∧ ∫ t, t ^ 2 ∂ν = 1 := by
  have _ := hQ.1; have hmv : Measurable (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪v, x⟫) := by fun_prop
  refine ⟨isProb_map_meas_of_prob hmv, (memLp_map_measure_iff aestronglyMeasurable_id
      hmv.aemeasurable).mpr ((innerSL ℝ v).comp_memLp' hQ.2),
    by change ∫ t, id t ∂(Q.map (fun x ↦ ⟪v, x⟫)) = 0
       rwa [integral_map hmv.aemeasurable continuous_id.aestronglyMeasurable],
    by rw [integral_map hmv.aemeasurable (by fun_prop)]; exact hs⟩

private lemma proj_unimodal_of_symmetricLinearUnimodal {Q : Measure (EuclideanSpace ℝ (Fin n))}
    (hQ : IsSymmetricLinearUnimodal Q) (v : EuclideanSpace ℝ (Fin n))
    (hm : ∫ x, ⟪v, x⟫ ∂Q = 0) : let ν := Q.map (fun x ↦ ⟪v, x⟫)
    ν.map Neg.neg = ν ∧ ConvexOn ℝ (Set.Iic 0) (cdf ν) ∧ ConcaveOn ℝ (Set.Ici 0) (cdf ν) := by
  have hv_mu : ⟪v, ∫ y, y ∂Q⟫ = 0 := by rwa [← integral_inner_eq_of_mem_M2 hQ.mem_M2 v]
  have h := unimodal_centered_proj_of_isSymmetricLinearUnimodal hQ v
  rwa [show (fun x ↦ ⟪v, x - ∫ y, y ∂Q⟫) = fun x ↦ ⟪v, x⟫ by
    ext x; rw [inner_sub_right, hv_mu, sub_zero]] at h

private lemma integral_id_eq_zero_of_isNegInvariant {ν : Measure ℝ}
    (hsym : ν.map Neg.neg = ν) : ∫ t, t ∂ν = 0 := by
  have h := integral_map (μ := ν) measurable_neg.aemeasurable
    (continuous_id.aestronglyMeasurable (μ := ν.map Neg.neg))
  rw [hsym] at h; have hneg := integral_neg (μ := ν) (fun x : ℝ ↦ x); dsimp at h hneg; linarith

private lemma memLp_dirac_two_real (a : ℝ) : MemLp (id : ℝ → ℝ) 2 (Measure.dirac a) :=
  (memLp_congr_ae ((ae_dirac_iff isClosed_singleton.measurableSet).mpr rfl)).mpr (memLp_const a)

private lemma memLp_two_combo {μ₁ μ₂ : Measure ℝ} {p q : ℝ} (h₁ : MemLp (id : ℝ → ℝ) 2 μ₁)
    (h₂ : MemLp (id : ℝ → ℝ) 2 μ₂) :
    MemLp (id : ℝ → ℝ) 2 (ENNReal.ofReal p • μ₁ + ENNReal.ofReal q • μ₂) :=
  memLp_add_measure.mpr
    ⟨h₁.smul_measure ENNReal.ofReal_ne_top, h₂.smul_measure ENNReal.ofReal_ne_top⟩

private lemma isProb_two_combo {μ₁ μ₂ : Measure ℝ} [IsProbabilityMeasure μ₁]
    [IsProbabilityMeasure μ₂] {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    IsProbabilityMeasure (ENNReal.ofReal p • μ₁ + ENNReal.ofReal q • μ₂) :=
  ⟨by simp [← ENNReal.ofReal_add hp hq, hpq]⟩

private lemma integral_two_combo {μ₁ μ₂ : Measure ℝ} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    {f : ℝ → ℝ} (h₁ : Integrable f μ₁) (h₂ : Integrable f μ₂) :
    ∫ x, f x ∂(ENNReal.ofReal p • μ₁ + ENNReal.ofReal q • μ₂) =
      p * ∫ x, f x ∂μ₁ + q * ∫ x, f x ∂μ₂ := by
  rw [integral_add_measure (h₁.smul_measure ENNReal.ofReal_ne_top)
      (h₂.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure]
  simp [smul_eq_mul, ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hq]

private lemma measureReal_two_combo {μ₁ μ₂ : Measure ℝ} [IsFiniteMeasure μ₁]
    [IsFiniteMeasure μ₂] {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (s : Set ℝ) :
    (ENNReal.ofReal p • μ₁ + ENNReal.ofReal q • μ₂).real s = p * μ₁.real s + q * μ₂.real s := by
  simp [Measure.real, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (measure_ne_top _ _)) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
    ENNReal.toReal_ofReal hp, ENNReal.toReal_ofReal hq]

private lemma quantile_eq_of_cdf_jump {ν : Measure ℝ}
    {a u : ℝ} (hu : u ∈ Set.Ioo 0 1) (ha : u ≤ cdf ν a) (hlt : ∀ y < a, cdf ν y < u) :
    ν.quantile u = a :=
  le_antisymm ((Measure.quantile_le_iff _ hu.1 hu.2).mpr ha)
    (le_of_not_gt fun h ↦ (hlt _ h).not_ge (Measure.le_cdf_quantile ν hu.2))

private lemma mem_intrinsic_embedE0 [NeZero n] (S : Set (Measure (EuclideanSpace ℝ (Fin n))))
    (R : Measure (EuclideanSpace ℝ (Fin n)) → (EuclideanSpace ℝ (Fin n) → ℝ) → ℝ)
    {ν : Measure ℝ} (hνS : embedE0 (n := n) ν ∈ S) (hm : ∫ t, t ∂ν = 0)
    (hs : ∫ t, t ^ 2 ∂ν = 1) :
    R (embedE0 (n := n) ν) (fun x ↦ ⟪unitBasisE0, x⟫) ∈ intrinsicStandardRiskSet S R :=
  ⟨embedE0 (n := n) ν, unitBasisE0, hνS,
    by rw [embedE0, integral_map (by fun_prop) (by fun_prop)]
       simpa [inner_unitBasisE0_smul] using hm,
    by rw [embedE0, integral_map (by fun_prop) (by fun_prop)]
       simpa [inner_unitBasisE0_smul] using hs, rfl⟩

private def twoPointStd (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal p • Measure.dirac (Real.sqrt ((1 - p) / p)) +
    ENNReal.ofReal (1 - p) • Measure.dirac (-Real.sqrt (p / (1 - p)))

private lemma twoPointStd_basic {p : ℝ} (hp : p ∈ Set.Ioo 0 1) :
    IsProbabilityMeasure (twoPointStd p) ∧ MemLp (id : ℝ → ℝ) 2 (twoPointStd p) ∧
      ∫ t, t ∂twoPointStd p = 0 ∧ ∫ t, t ^ 2 ∂twoPointStd p = 1 := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  refine ⟨isProb_two_combo hp.1.le h1p.le (by ring),
    memLp_two_combo (memLp_dirac_two_real _) (memLp_dirac_two_real _), ?_, ?_⟩
  · rw [twoPointStd, integral_two_combo hp.1.le h1p.le (f := fun t : ℝ ↦ t)
      (integrable_dirac (by simp)) (integrable_dirac (by simp)), integral_dirac, integral_dirac,
      Real.sqrt_div h1p.le, Real.sqrt_div hp.1.le]
    field_simp [(Real.sqrt_pos.mpr hp.1).ne', (Real.sqrt_pos.mpr h1p).ne']
    rw [Real.sq_sqrt hp.1.le, Real.sq_sqrt h1p.le]; ring
  · rw [twoPointStd, integral_two_combo hp.1.le h1p.le (f := fun t : ℝ ↦ t ^ 2)
      (integrable_dirac (by simp)) (integrable_dirac (by simp)), integral_dirac, integral_dirac,
      neg_sq, Real.sq_sqrt (div_nonneg h1p.le hp.1.le), Real.sq_sqrt (div_nonneg hp.1.le h1p.le)]
    field_simp [hp.1.ne', h1p.ne']; ring

private lemma twoPointStd_quantile {p u : ℝ} (hp : p ∈ Set.Ioo 0 1) (hu : u ∈ Set.Ioo 0 1)
    (hpu : 1 - p < u) : (twoPointStd p).quantile u = Real.sqrt ((1 - p) / p) := by
  have _ := (twoPointStd_basic hp).1; set a := Real.sqrt ((1 - p) / p)
  set b := Real.sqrt (p / (1 - p))
  have hba : -b ≤ a := (neg_nonpos.mpr (Real.sqrt_nonneg _)).trans (Real.sqrt_nonneg _)
  have hcdf (x : ℝ) : cdf (twoPointStd p) x =
      p * (if a ≤ x then 1 else 0) + (1 - p) * (if -b ≤ x then 1 else 0) := by
    rw [cdf_eq_real, twoPointStd, measureReal_two_combo hp.1.le (sub_pos.mpr hp.2).le,
      ← cdf_eq_real, ← cdf_eq_real, cdf_dirac_apply, cdf_dirac_apply]
  refine quantile_eq_of_cdf_jump hu (by rw [hcdf a]; simp [hba]; linarith [hu.2]) fun y hy ↦ by
    rw [hcdf y, ite_eq_right_iff.mpr fun h ↦ absurd h hy.not_ge]; split_ifs <;> linarith [hp.2]

private def symTwo (a : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 / 2) • Measure.dirac a + ENNReal.ofReal (1 / 2) • Measure.dirac (-a)

private def symThreePoint (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal (2 * p) • symTwo (1 / Real.sqrt (2 * p)) +
    ENNReal.ofReal (1 - 2 * p) • Measure.dirac 0

private lemma symThreePoint_basic {p : ℝ} (hp0 : 0 < p) (hp1 : 2 * p ≤ 1) :
    IsProbabilityMeasure (symThreePoint p) ∧ MemLp (id : ℝ → ℝ) 2 (symThreePoint p) ∧
      ∫ t, t ∂symThreePoint p = 0 ∧ ∫ t, t ^ 2 ∂symThreePoint p = 1 ∧
      (symThreePoint p).map Neg.neg = symThreePoint p := by
  set a := 1 / Real.sqrt (2 * p); have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have _ : IsProbabilityMeasure (symTwo a) := isProb_two_combo h12 h12 (by ring)
  have hlp2 : MemLp (id : ℝ → ℝ) 2 (symTwo a) :=
    memLp_two_combo (memLp_dirac_two_real _) (memLp_dirac_two_real _)
  have hsym2 : (symTwo a).map Neg.neg = symTwo a := by
    rw [symTwo, Measure.map_add _ _ measurable_neg, Measure.map_smul _ measurable_neg.aemeasurable,
      Measure.map_smul _ measurable_neg.aemeasurable, Measure.map_dirac' measurable_neg,
      Measure.map_dirac' measurable_neg, neg_neg, add_comm]
  have h2p : 0 ≤ 2 * p := by linarith
  have hsym3 : (symThreePoint p).map Neg.neg = symThreePoint p := by
    rw [symThreePoint, Measure.map_add _ _ measurable_neg,
      Measure.map_smul _ measurable_neg.aemeasurable, Measure.map_smul _
        measurable_neg.aemeasurable, hsym2, Measure.map_dirac' measurable_neg, neg_zero]
  refine ⟨isProb_two_combo h2p (sub_nonneg.mpr hp1) (by ring), memLp_two_combo hlp2
    (memLp_dirac_two_real _), integral_id_eq_zero_of_isNegInvariant hsym3, ?_, hsym3⟩
  rw [symThreePoint, integral_two_combo h2p (sub_nonneg.mpr hp1) (f := fun t : ℝ ↦ t ^ 2)
      hlp2.integrable_sq (integrable_dirac (by simp)), symTwo, integral_two_combo h12 h12
      (f := fun t : ℝ ↦ t ^ 2) (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac, integral_dirac, neg_sq]
  dsimp [a]; rw [div_pow, one_pow, Real.sq_sqrt h2p]; field_simp [hp0.ne']; ring

private lemma symThreePoint_quantile_of_gt {p u : ℝ} (hp0 : 0 < p) (hp1 : 2 * p ≤ 1)
    (hu : u ∈ Set.Ioo 0 1) (h1p : 1 - p < u) :
    (symThreePoint p).quantile u = 1 / Real.sqrt (2 * p) := by
  set a := 1 / Real.sqrt (2 * p); have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have _ : IsProbabilityMeasure (symTwo a) := isProb_two_combo h12 h12 (by ring)
  have _ := (symThreePoint_basic hp0 hp1).1; have ha : 0 ≤ a := by positivity
  have hcdf (x : ℝ) : cdf (symThreePoint p) x = p * (if a ≤ x then 1 else 0) +
      p * (if -a ≤ x then 1 else 0) + (1 - 2 * p) * (if 0 ≤ x then 1 else 0) := by
    rw [cdf_eq_real, symThreePoint, measureReal_two_combo (by linarith) (sub_nonneg.mpr hp1),
      symTwo, measureReal_two_combo h12 h12, ← cdf_eq_real, ← cdf_eq_real, ← cdf_eq_real,
      cdf_dirac_apply, cdf_dirac_apply, cdf_dirac_apply]; ring
  refine quantile_eq_of_cdf_jump hu
    (by rw [hcdf a]; simp [(neg_nonpos.mpr ha).trans ha, ha]; linarith [hu.2]) fun y hy ↦ by
      rw [hcdf y, ite_eq_right_iff.mpr fun h ↦ absurd h hy.not_ge]; split_ifs <;> linarith

private def symUnifMix (q : ℝ) : Measure ℝ :=
  ENNReal.ofReal (1 - q) • Measure.dirac 0 + ENNReal.ofReal q •
    TauCeti.Probability.uniformMeasure (-Real.sqrt (3 / q)) (Real.sqrt (3 / q))

private lemma symUnifMix_props {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    IsProbabilityMeasure (symUnifMix q) ∧ MemLp (id : ℝ → ℝ) 2 (symUnifMix q) ∧
      ∫ t, t ∂symUnifMix q = 0 ∧ ∫ t, t ^ 2 ∂symUnifMix q = 1 ∧
      (symUnifMix q).map Neg.neg = symUnifMix q ∧
      ConvexOn ℝ (Set.Iic 0) (cdf (symUnifMix q)) ∧
      ConcaveOn ℝ (Set.Ici 0) (cdf (symUnifMix q)) := by
  set b := Real.sqrt (3 / q); have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hbb : -b < b := by linarith
  let U := TauCeti.Probability.uniformMeasure (-b) b
  have _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hbb
  have hlp_u : MemLp (id : ℝ → ℝ) 2 U := MeasureTheory.MemLp.of_bound aestronglyMeasurable_id b <|
    by filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure (a := -b) (b := b)] with x hx
       rw [Real.norm_eq_abs]; exact abs_le.mpr ⟨hx.1.le, hx.2⟩
  have hsym_u : U.map Neg.neg = U := by
    dsimp [U]; rw [TauCeti.Probability.uniformMeasure_eq_smul,
      Measure.map_smul _ measurable_neg.aemeasurable, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    congr 1; ext s hs
    have hpre : Neg.neg ⁻¹' s ∩ Set.Ioo (-b) b = Neg.neg ⁻¹' (s ∩ Set.Ioo (-b) b) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo]
      exact ⟨fun ⟨h1, _, _⟩ ↦ ⟨h1, by linarith, by linarith⟩,
        fun ⟨h1, _, _⟩ ↦ ⟨h1, by linarith, by linarith⟩⟩
    rw [Measure.map_apply measurable_neg hs, Measure.restrict_apply (measurable_neg hs),
      Measure.restrict_apply hs, hpre, ← Measure.map_apply measurable_neg
        (hs.inter measurableSet_Ioo), (Measure.measurePreserving_neg (volume : Measure ℝ)).map_eq]
  have hsym : (symUnifMix q).map Neg.neg = symUnifMix q := by
    rw [symUnifMix, Measure.map_add _ _ measurable_neg, Measure.map_smul _
        measurable_neg.aemeasurable, Measure.map_smul _ measurable_neg.aemeasurable,
      Measure.map_dirac' measurable_neg, neg_zero, hsym_u]
  have hs_u : ∫ t, t ^ 2 ∂U = q⁻¹ := by
    have hv := variance_of_integral_eq_zero (hlp_u.integrable one_le_two).aemeasurable
      (integral_id_eq_zero_of_isNegInvariant hsym_u)
    change Var[id; U] = ∫ t, t ^ 2 ∂U at hv
    rw [← hv, TauCeti.Probability.variance_id_uniformMeasure hbb,
      show (b - -b) ^ 2 / 12 = b ^ 2 / 3 by ring, Real.sq_sqrt (by positivity)]
    field_simp [hq0.ne']
  have _ : IsProbabilityMeasure (symUnifMix q) :=
    isProb_two_combo (sub_nonneg.mpr hq1) hq0.le (by ring)
  have hfn : cdf (symUnifMix q) = fun x ↦ (1 - q) * cdf (Measure.dirac 0) x + q * cdf U x := by
    ext x; rw [cdf_eq_real, symUnifMix, measureReal_two_combo (sub_nonneg.mpr hq1) hq0.le,
      ← cdf_eq_real, ← cdf_eq_real]
  have hu_conv : ConvexOn ℝ (Set.Iic 0) (cdf U) := by
    refine ((convexOn_const 0 (convex_Iic 0)).sup (((convexOn_id (convex_Iic 0)).add
      (convexOn_const b (convex_Iic 0))).smul (inv_nonneg.mpr (by positivity : 0 ≤ 2 * b)))).congr
      fun x hx ↦ ?_
    rw [TauCeti.Probability.cdf_uniformMeasure hbb x]
    simp only [Pi.sup_apply, Pi.add_apply, id_eq, smul_eq_mul]; by_cases h1 : x ≤ -b
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
        max_eq_left (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, ite_eq_right_iff.mpr fun h ↦ absurd h
        (by linarith [show x ≤ 0 from hx]), max_eq_right (mul_nonneg (by positivity) (by linarith))]
      ring
  have hu_conc : ConcaveOn ℝ (Set.Ici 0) (cdf U) := by
    refine ((concaveOn_const 1 (convex_Ici 0)).inf (((concaveOn_id (convex_Ici 0)).add
      (concaveOn_const b (convex_Ici 0))).smul (inv_nonneg.mpr (by positivity : 0 ≤ 2 * b)))).congr
      fun x hx ↦ ?_
    rw [TauCeti.Probability.cdf_uniformMeasure hbb x, ite_eq_right_iff.mpr fun h ↦ absurd h
      (by linarith [show 0 ≤ x from hx])]
    simp only [Pi.inf_apply, Pi.add_apply, id_eq, smul_eq_mul]
    by_cases h1 : b ≤ x
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
        min_eq_left (by rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]; linarith)]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
        min_eq_right (by rw [← div_eq_inv_mul, div_le_one (by positivity)]; linarith)]; ring
  refine ⟨‹_›, memLp_two_combo (memLp_dirac_two_real 0) hlp_u,
    integral_id_eq_zero_of_isNegInvariant hsym, ?_, hsym,
    hfn ▸ (cdf_dirac_zero_convex_concave.1.smul (sub_nonneg.mpr hq1)).add (hu_conv.smul hq0.le),
    hfn ▸ (cdf_dirac_zero_convex_concave.2.smul (sub_nonneg.mpr hq1)).add (hu_conc.smul hq0.le)⟩
  rw [symUnifMix, integral_two_combo (sub_nonneg.mpr hq1) hq0.le (f := fun t : ℝ ↦ t ^ 2)
    (integrable_dirac (by simp)) hlp_u.integrable_sq, integral_dirac, hs_u]
  simp [mul_inv_cancel₀ hq0.ne']

private lemma symUnifMix_setIntegral_Ioo {q t : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (ht0 : 0 < t) (htq : t ≤ q / 2) :
    ∫ u in Set.Ioo (1 - t) 1, (symUnifMix q).quantile u =
      Real.sqrt (3 / q) / q * (t * (q - t)) := by
  set b := Real.sqrt (3 / q); have hb : 0 < b := Real.sqrt_pos.mpr (by positivity)
  have hbb : -b < b := by linarith
  let U := TauCeti.Probability.uniformMeasure (-b) b
  have _ := TauCeti.Probability.isProbabilityMeasure_uniformMeasure hbb
  have _ := (symUnifMix_props hq0 hq1).1
  have hcdf (x : ℝ) : cdf (symUnifMix q) x = (1 - q) * (if 0 ≤ x then 1 else 0) + q * cdf U x := by
    rw [cdf_eq_real, symUnifMix, measureReal_two_combo (sub_nonneg.mpr hq1) hq0.le,
      ← cdf_eq_real, ← cdf_eq_real, cdf_dirac_apply]
  have hquant (u : ℝ) (hu : u ∈ Set.Ioo (1 - t) 1) :
      (symUnifMix q).quantile u = b / q * (2 * u - (2 - q)) := by
    set z := b / q * (2 * u - (2 - q))
    have hz0 : 0 ≤ z := mul_nonneg (div_nonneg hb.le hq0.le) (by linarith [hu.1])
    have hzb : z < b := by
      dsimp [z]; rw [div_mul_eq_mul_div, div_lt_iff₀ hq0]
      exact mul_lt_mul_of_pos_left (by linarith [hu.2]) hb
    refine quantile_eq_of_cdf_jump ⟨by linarith [hu.1], hu.2⟩ (le_of_eq (Eq.symm ?_))
        fun y hy ↦ ?_
    · rw [hcdf z, TauCeti.Probability.cdf_uniformMeasure hbb z, ite_eq_left_iff.mpr fun h ↦ absurd
        hz0 h, ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith), ite_eq_right_iff.mpr fun h ↦
        absurd h hzb.not_ge]; dsimp [z]; field_simp [hq0.ne', hb.ne']; ring
    · rw [hcdf y]; by_cases hy0 : 0 ≤ y
      · rw [TauCeti.Probability.cdf_uniformMeasure hbb y, ite_eq_left_iff.mpr fun h ↦ absurd hy0 h,
          ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith),
          ite_eq_right_iff.mpr fun h ↦ absurd h (hy.trans hzb).not_ge]
        have : (1 - q) + q * ((z - -b) / (b - -b)) = u := by
          dsimp [z]; field_simp [hb.ne', hq0.ne']; ring
        nlinarith [show (y - -b) / (b - -b) < (z - -b) / (b - -b) by gcongr]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hy0, mul_zero, zero_add]
        have h0 : cdf U y ≤ 1 / 2 := by
          rw [TauCeti.Probability.cdf_uniformMeasure hbb y]
          split_ifs
          exacts [by norm_num, by linarith, by rw [div_le_iff₀ (by positivity)]; linarith]
        nlinarith [hu.1]
  rw [setIntegral_congr_fun measurableSet_Ioo hquant, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (f := fun x : ℝ ↦ 2 * x) ((continuous_const.mul
      continuous_id).intervalIntegrable (1 - t) 1) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const, smul_eq_mul]
  ring

end StandardizedOneDimTools

/-! ### 2. Quantile Symmetry and Splitting Tools -/

section QuantileSymmetryTools

private lemma quantile_neg_ae_of_isNegInvariant {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsym : ν.map Neg.neg = ν) :
    ∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), ν.quantile (1 - u) = -ν.quantile u := by
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [compl_mem_ae_iff.mpr
    ((Measure.monotoneOn_quantile ν).countable_not_continuousWithinAt.measure_zero _)] with u huE hu
  have hci : ContinuousWithinAt ν.quantile (Set.Ioi u) u :=
    ((by by_contra hc; exact huE ⟨hu, hc⟩ : ContinuousWithinAt ν.quantile (Set.Ioo 0 1) u
      ).continuousAt (Ioo_mem_nhds hu.1 hu.2)).continuousWithinAt
  have hq := Measure.quantile_neg_of_continuousWithinAt (μ := ν) (t := 1 - u)
    (sub_pos.mpr hu.2) (sub_lt_self 1 hu.1) (by rwa [sub_sub_cancel])
  rwa [Measure.neg_def, hsym, sub_sub_cancel] at hq

private lemma setIntegral_Ioo_quantile_neg_symm {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsym : ν.map Neg.neg = ν) (f : ℝ → ℝ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ u in Set.Ioo (0 : ℝ) t, f (ν.quantile u) =
      ∫ u in Set.Ioo (1 - t) 1, f (-ν.quantile u) := by
  have hcomp := intervalIntegral.integral_comp_sub_left (fun u ↦ f (ν.quantile u)) 1 (a := 1 - t)
    (b := 1); rw [sub_self, sub_sub_cancel] at hcomp
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht0, ← hcomp,
    intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (s := Set.Ioo (1 - t) 1)
    (Set.Ioo_subset_Ioo (by linarith) le_rfl) (quantile_neg_ae_of_isNegInvariant hsym)] with u hu
  rw [hu]

private lemma setIntegral_Ioo_split {f : ℝ → ℝ} (hf : IntegrableOn f (Set.Ioo 0 1))
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∫ u in Set.Ioo (0 : ℝ) 1, f u =
      (∫ u in Set.Ioo (0 : ℝ) t, f u) + ∫ u in Set.Ioo t 1, f u := by
  have hint := hf.congr_set_ae Ioo_ae_eq_Ioc.symm
  have h := setIntegral_union (μ := volume)
    (Set.disjoint_left.mpr fun x h1 h2 ↦ by linarith [h1.2, h2.1]) measurableSet_Ioc
    (hint.mono_set (Set.Ioc_subset_Ioc_right ht1)) (hint.mono_set (Set.Ioc_subset_Ioc_left ht0))
  rwa [Set.Ioc_union_Ioc_eq_Ioc ht0 ht1, integral_Ioc_eq_integral_Ioo,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo] at h

private lemma setIntegral_quantile_Ioo_min {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_int : Integrable id ν) (hm : ∫ t, t ∂ν = 0) (hsym : ν.map Neg.neg = ν)
    {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    ∫ u in Set.Ioo (1 - β) 1, ν.quantile u =
      ∫ u in Set.Ioo (1 - min β (1 - β)) 1, ν.quantile u := by
  rcases le_total β (1 - β) with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, sub_sub_cancel]
    have h1β : 1 - β ∈ Set.Ioo (0 : ℝ) 1 := ⟨sub_pos.mpr hβ.2, sub_lt_self 1 hβ.1⟩
    have hzero : ∫ u in Set.Ioo (0 : ℝ) (1 - β), ν.quantile u =
        -∫ u in Set.Ioo β 1, ν.quantile u := by
      simpa only [id_eq, sub_sub_cancel, integral_neg] using
        setIntegral_Ioo_quantile_neg_symm hsym id h1β.1.le h1β.2.le
    have hsum := setIntegral_Ioo_split ((Measure.integrableOn_quantile_iff ν).mpr hν_int)
      h1β.1.le h1β.2.le
    rw [Measure.setIntegral_quantile_eq_integral, hm, hzero] at hsum; linarith

private lemma setIntegral_quantile_sq_Ioo_tot {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hs : ∫ t, t ^ 2 ∂ν = 1) : ∫ u in Set.Ioo (0 : ℝ) 1, ν.quantile u ^ 2 = 1 := by
  have heq := (integral_map (μ := volume.restrict (Set.Ioo (0 : ℝ) 1))
    (Measure.measurable_quantile ν).aemeasurable (f := fun x : ℝ ↦ x ^ 2)
    (Continuous.aestronglyMeasurable (by fun_prop))).symm
  rwa [Measure.map_quantile_volume_Ioo ν, hs] at heq

private lemma sq_setIntegral_Ioo_quantile_le {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_lp : MemLp (id : ℝ → ℝ) 2 ν) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    (∫ u in Set.Ioo a b, ν.quantile u) ^ 2 ≤ (b - a) * ∫ u in Set.Ioo a b, ν.quantile u ^ 2 := by
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (μ := volume.restrict (Set.Ioo a b)) (memLp_const (1 : ℝ))
    ((hν_lp.comp_measurePreserving (Measure.measurePreserving_quantile ν)).mono_measure
      (Measure.restrict_mono (Set.Ioo_subset_Ioo ha hb) le_rfl))
  simpa [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)] using hcs

private lemma setIntegral_quantile_sq_Ioo_le_half {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_lp : MemLp (id : ℝ → ℝ) 2 ν) (hs : ∫ t, t ^ 2 ∂ν = 1) (hsym : ν.map Neg.neg = ν)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    ∫ u in Set.Ioo (1 - t) 1, ν.quantile u ^ 2 ≤ 1 / 2 := by
  have hint_sq : IntegrableOn (fun u ↦ ν.quantile u ^ 2) (Set.Ioo 0 1) :=
    (hν_lp.comp_measurePreserving (Measure.measurePreserving_quantile ν)).integrable_sq
  have hzero : ∫ u in Set.Ioo (0 : ℝ) t, ν.quantile u ^ 2 =
      ∫ u in Set.Ioo (1 - t) 1, ν.quantile u ^ 2 :=
    (setIntegral_Ioo_quantile_neg_symm hsym (· ^ 2) ht0.le (by linarith)).trans
      (setIntegral_congr_fun measurableSet_Ioo fun _ _ ↦ neg_sq _)
  have hmono : ∫ u in Set.Ioo t 1, ν.quantile u ^ 2 ≥ ∫ u in Set.Ioo (1 - t) 1, ν.quantile u ^ 2 :=
    setIntegral_mono_set (hint_sq.mono_set (Set.Ioo_subset_Ioo ht0.le le_rfl))
      (ae_restrict_of_forall_mem measurableSet_Ioo fun _ _ ↦ sq_nonneg _)
      (ae_of_all _ (Set.Ioo_subset_Ioo (by linarith) le_rfl))
  have hsum := setIntegral_Ioo_split hint_sq ht0.le (by linarith)
  rw [setIntegral_quantile_sq_Ioo_tot hs, hzero] at hsum; linarith

end QuantileSymmetryTools

/-! ### 3. Proposition 8 (`proposition:CVaR`): Standard Risk Coefficient for CVaR -/

section Proposition8CVaR

variable {n : ℕ}

private lemma cvar_upper_M2 {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_lp : MemLp (id : ℝ → ℝ) 2 ν) (hm : ∫ t, t ∂ν = 0) (hs : ∫ t, t ^ 2 ∂ν = 1)
    {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    β⁻¹ * ∫ u in Set.Ioo (1 - β) 1, ν.quantile u ≤ Real.sqrt ((1 - β) / β) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2; have hβ1 : 1 - β ≤ 1 := by linarith [hβ.1]
  have hq_sq : IntegrableOn (fun u ↦ ν.quantile u ^ 2) (Set.Ioo 0 1) :=
    (hν_lp.comp_measurePreserving (Measure.measurePreserving_quantile ν)).integrable_sq
  have hsum1 := setIntegral_Ioo_split ((Measure.integrableOn_quantile_iff ν).mpr
    (hν_lp.integrable one_le_two)) h1β.le hβ1
  have hsum2 := setIntegral_Ioo_split hq_sq h1β.le hβ1
  rw [Measure.setIntegral_quantile_eq_integral, hm] at hsum1
  rw [setIntegral_quantile_sq_Ioo_tot hs] at hsum2
  have hcs1 := sq_setIntegral_Ioo_quantile_le hν_lp h1β.le hβ1 le_rfl
  have hcs2 := sq_setIntegral_Ioo_quantile_le hν_lp le_rfl h1β.le hβ1
  have h0 : ∫ u in Set.Ioo (0 : ℝ) (1 - β), ν.quantile u =
      -∫ u in Set.Ioo (1 - β) 1, ν.quantile u := by linarith
  rw [sub_sub_cancel] at hcs1; rw [sub_zero, h0, neg_sq] at hcs2
  have hI : (∫ u in Set.Ioo (1 - β) 1, ν.quantile u) ^ 2 ≤ β * (1 - β) := by
    nlinarith [mul_le_mul_of_nonneg_left hcs1 h1β.le, mul_le_mul_of_nonneg_left hcs2 hβ.1.le]
  refine Real.le_sqrt_of_sq_le ?_
  rw [mul_pow, inv_pow, ← div_eq_inv_mul, div_le_div_iff₀ (sq_pos_of_pos hβ.1) hβ.1]
  nlinarith [hI, hβ.1]

/-- **Proposition 8 (`proposition:CVaR`, Part (i)) — Intrinsic formula**:
for `β ∈ (0, 1)` and `n ≥ 1`, `intrinsicStandardRiskCoeff (M2 n) (cvarRiskFamily β) =
√((1 - β) / β)`. -/
theorem intrinsicStandardRiskCoeff_cvar_M2 [NeZero n] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    intrinsicStandardRiskCoeff (M2 n) (cvarRiskFamily β) = Real.sqrt ((1 - β) / β) := by
  have hub : ∀ val ∈ intrinsicStandardRiskSet (M2 n) (cvarRiskFamily β),
      val ≤ Real.sqrt ((1 - β) / β) := by
    rintro _ ⟨Q, v, hQ, hm, hs, rfl⟩; obtain ⟨_, hlp, hm', hs'⟩ := mem_M2_proj_moments hQ v hm hs
    rw [cvarRiskFamily_apply]; exact cvar_upper_M2 hlp hm' hs' hβ
  obtain ⟨_, hlp, hm, hs⟩ := twoPointStd_basic hβ
  have hmem := mem_intrinsic_embedE0 (M2 n) (cvarRiskFamily β) (embedE0_mem_M2 (n := n) hlp) hm hs
  rw [cvarRiskFamily_apply, embedE0_map_inner, setIntegral_congr_fun measurableSet_Ioo (fun u hu ↦
      twoPointStd_quantile hβ ⟨(sub_pos.mpr hβ.2).trans hu.1, hu.2⟩ hu.1), setIntegral_const,
    Measure.real, Real.volume_Ioo, sub_sub_cancel, ENNReal.toReal_ofReal hβ.1.le, smul_eq_mul,
    ← mul_assoc, inv_mul_cancel₀ hβ.1.ne', one_mul] at hmem
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨_, hub⟩ hmem)

/-- **Proposition 8 (`proposition:CVaR`, Part (i)) — Parameter-dependent form**. -/
theorem standardRiskCoeff_cvar_M2 {β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    (μ : EuclideanSpace ℝ (Fin n)) {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef)
    {w : EuclideanSpace ℝ (Fin n)} (hw : 0 < ⟪w, S₀.toEuclideanLin w⟫) :
    standardRiskCoeff (M2 n) (cvarRiskFamily β) μ S₀ w = Real.sqrt ((1 - β) / β) := by
  have _ : NeZero n := neZero_of_inner_pos hw; obtain ⟨_, hlp, hm, hs⟩ := twoPointStd_basic hβ
  rw [standardRiskCoeff_eq_intrinsic (isStableAmbiguitySet_M2 n)
      ⟨embedE0 (twoPointStd β), embedE0_mem_M2 (n := n) hlp, embedE0_covMatrix_ne_zero hlp hm hs⟩
      (isLawInvariantFamily_cvarRiskFamily β (M2 n)) μ hS₀ hw,
    intrinsicStandardRiskCoeff_cvar_M2 hβ]

private lemma cvar_upper_sym_half {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_lp : MemLp (id : ℝ → ℝ) 2 ν) (hs : ∫ t, t ^ 2 ∂ν = 1) (hsym : ν.map Neg.neg = ν)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    ∫ u in Set.Ioo (1 - t) 1, ν.quantile u ≤ Real.sqrt (t / 2) := by
  have hcs := sq_setIntegral_Ioo_quantile_le hν_lp (a := 1 - t) (by linarith) (by linarith) le_rfl
  rw [sub_sub_cancel] at hcs
  exact Real.le_sqrt_of_sq_le
    (hcs.trans (by nlinarith [setIntegral_quantile_sq_Ioo_le_half hν_lp hs hsym ht0 ht1, ht0.le]))

/-- **Proposition 8 (`proposition:CVaR`, Part (ii)) — Intrinsic formula**:
for `β ∈ (0, 1)` and `n ≥ 1`,
`intrinsicStandardRiskCoeff {Q | IsSymmetricDist Q} (cvarRiskFamily β) =
if β < 1 / 2 then √(1 / (2 * β)) else √(1 - β) / (√2 * β)`. -/
theorem intrinsicStandardRiskCoeff_cvar_symmetricDist [NeZero n] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    intrinsicStandardRiskCoeff {Q : Measure (EuclideanSpace ℝ (Fin n)) | IsSymmetricDist Q}
        (cvarRiskFamily β) =
      if β < 1 / 2 then Real.sqrt (1 / (2 * β)) else Real.sqrt (1 - β) / (Real.sqrt 2 * β) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2; set p := min β (1 - β)
  have hp0 : 0 < p := lt_min hβ.1 h1β
  have hp1 : 2 * p ≤ 1 := by
    dsimp [p]; rcases le_total β (1 - β) with h | h <;> simp [h] <;> linarith
  have hmatch : β⁻¹ * Real.sqrt (p / 2) =
      if β < 1 / 2 then Real.sqrt (1 / (2 * β)) else Real.sqrt (1 - β) / (Real.sqrt 2 * β) := by
    by_cases hlt : β < 1 / 2
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h, show p = β from min_eq_left (by linarith),
        ← Real.sqrt_sq (inv_nonneg.mpr hβ.1.le), ← Real.sqrt_mul (sq_nonneg _)]
      congr 1; field_simp [hβ.1.ne']
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt,
        show p = 1 - β from min_eq_right (by linarith), Real.sqrt_div h1β.le]; ring
  have hub : ∀ val ∈ intrinsicStandardRiskSet
      {Q : Measure (EuclideanSpace ℝ (Fin n)) | IsSymmetricDist Q} (cvarRiskFamily β),
      val ≤ if β < 1 / 2 then Real.sqrt (1 / (2 * β))
        else Real.sqrt (1 - β) / (Real.sqrt 2 * β) := by
    rintro _ ⟨Q, v, hQ, hm, hs, rfl⟩; obtain ⟨_, hlp, hm', hs'⟩ := mem_M2_proj_moments hQ.1 v hm hs
    have hsym : (Q.map fun x ↦ ⟪v, x⟫).map Neg.neg = Q.map fun x ↦ ⟪v, x⟫ := by
      have hv_mu : ⟪v, ∫ y, y ∂Q⟫ = 0 := by rwa [← integral_inner_eq_of_mem_M2 hQ.1 v]
      let f : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ ⟪v, z⟫; have hf : Measurable f := by fun_prop
      rw [Measure.map_map measurable_neg (by fun_prop), show Neg.neg ∘ (fun x ↦ ⟪v, x⟫) =
          f ∘ (fun x ↦ (∫ y, y ∂Q) - x) by ext x; simp [f, inner_sub_right, hv_mu],
        show (fun x ↦ ⟪v, x⟫) = f ∘ (fun x ↦ x - ∫ y, y ∂Q) by
          ext x; simp [f, inner_sub_right, hv_mu], ← Measure.map_map hf (by fun_prop),
        ← Measure.map_map hf (by fun_prop), symmetricDist_map_sub_mean_eq hQ]
    rw [cvarRiskFamily_apply, setIntegral_quantile_Ioo_min (hlp.integrable one_le_two) hm' hsym hβ,
      ← hmatch]
    exact mul_le_mul_of_nonneg_left (cvar_upper_sym_half hlp hs' hsym hp0 (by linarith))
      (inv_nonneg.mpr hβ.1.le)
  obtain ⟨_, hlp, hm, hs, hsym⟩ := symThreePoint_basic hp0 hp1
  have hmem := mem_intrinsic_embedE0 {Q : Measure (EuclideanSpace ℝ (Fin n)) | IsSymmetricDist Q}
    (cvarRiskFamily β) (embedE0_isSymmetricDist (n := n) hlp hsym) hm hs
  have hsq_p : β⁻¹ * (p * (1 / Real.sqrt (2 * p))) = β⁻¹ * Real.sqrt (p / 2) := by
    rw [Real.sqrt_div hp0.le, Real.sqrt_mul zero_le_two]
    field_simp [(Real.sqrt_pos.mpr hp0).ne', (Real.sqrt_pos.mpr two_pos).ne']
    rw [Real.sq_sqrt hp0.le]
  rw [cvarRiskFamily_apply, embedE0_map_inner,
    setIntegral_quantile_Ioo_min (hlp.integrable one_le_two) hm hsym hβ,
    setIntegral_congr_fun measurableSet_Ioo (fun u hu ↦
      symThreePoint_quantile_of_gt hp0 hp1 ⟨(by linarith : 0 < 1 - p).trans hu.1, hu.2⟩ hu.1),
    setIntegral_const, Measure.real, Real.volume_Ioo, sub_sub_cancel,
    ENNReal.toReal_ofReal hp0.le, smul_eq_mul, hsq_p, hmatch] at hmem
  exact le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨_, hub⟩ hmem)

/-- **Proposition 8 (`proposition:CVaR`, Part (ii)) — Parameter-dependent form**. -/
theorem standardRiskCoeff_cvar_symmetricDist {β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    (μ : EuclideanSpace ℝ (Fin n)) {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef)
    {w : EuclideanSpace ℝ (Fin n)} (hw : 0 < ⟪w, S₀.toEuclideanLin w⟫) :
    standardRiskCoeff {Q : Measure (EuclideanSpace ℝ (Fin n)) | IsSymmetricDist Q}
        (cvarRiskFamily β) μ S₀ w =
      if β < 1 / 2 then Real.sqrt (1 / (2 * β)) else Real.sqrt (1 - β) / (Real.sqrt 2 * β) := by
  have _ : NeZero n := neZero_of_inner_pos hw
  obtain ⟨_, hlp, hm, hs, hsym⟩ := symThreePoint_basic (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  rw [standardRiskCoeff_eq_intrinsic (isStableAmbiguitySet_symmetricDist n)
      ⟨embedE0 (symThreePoint (1 / 2)), embedE0_isSymmetricDist (n := n) hlp hsym,
        embedE0_covMatrix_ne_zero hlp hm hs⟩ (isLawInvariantFamily_cvarRiskFamily β _) μ hS₀ hw,
    intrinsicStandardRiskCoeff_cvar_symmetricDist hβ]

private lemma poly_ineq_le_third {τ b : ℝ} (hτ : 0 < τ) (hb : 0 ≤ b) :
    max (b - τ) 0 ^ 2 / 2 ≤ 2 / (27 * τ) * b ^ 3 := by
  by_cases h : b ≤ τ
  · rw [max_eq_right (sub_nonpos.mpr h), zero_pow two_ne_zero, zero_div]; positivity
  · rw [max_eq_left (sub_nonneg.mpr (lt_of_not_ge h).le), div_le_iff₀ two_pos,
      show 2 / (27 * τ) * b ^ 3 * 2 = 4 * b ^ 3 / (27 * τ) by ring, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg (b - 3 * τ), show 0 ≤ 4 * b - 3 * τ by linarith]

private lemma poly_ineq_gt_third {τ b : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : 3 * τ < Real.sqrt 3)
    (hb : 0 ≤ b) : max (b - τ) 0 ^ 2 / 2 ≤
      (3 - 4 * Real.sqrt 3 * τ + 3 * τ ^ 2) / (4 * Real.sqrt 3) * b +
        (3 - τ ^ 2) / (12 * Real.sqrt 3) * b ^ 3 := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs3_3 : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hs3_sq]
  have hc2 : 0 ≤ 3 - τ ^ 2 := by nlinarith [hs3_sq]
  by_cases h : b ≤ τ
  · have hc0 : 0 ≤ 3 - 4 * Real.sqrt 3 * τ + 3 * τ ^ 2 := by
      rw [show 3 - 4 * Real.sqrt 3 * τ + 3 * τ ^ 2 = (Real.sqrt 3 - τ) * (Real.sqrt 3 - 3 * τ) by
        nlinarith [hs3_sq]]; exact mul_nonneg (by linarith) (by linarith)
    rw [max_eq_right (sub_nonpos.mpr h), zero_pow two_ne_zero, zero_div]; positivity
  · have hbt : τ < b := lt_of_not_ge h
    have hid : 12 * Real.sqrt 3 * ((3 - 4 * Real.sqrt 3 * τ + 3 * τ ^ 2) / (4 * Real.sqrt 3) * b +
          (3 - τ ^ 2) / (12 * Real.sqrt 3) * b ^ 3 - (b - τ) ^ 2 / 2) =
        (b - Real.sqrt 3) ^ 2 * ((3 - τ ^ 2) * b - 2 * Real.sqrt 3 * τ ^ 2) := by
      field_simp [hs3.ne']; ring_nf; simp only [hs3_sq, hs3_3]; ring
    rw [max_eq_left (sub_nonneg.mpr hbt.le)]
    linarith [nonneg_of_mul_nonneg_right (hid ▸ mul_nonneg (sq_nonneg _)
      (by nlinarith [mul_le_mul_of_nonneg_left hbt.le hc2])) (by positivity)]

private lemma setLIntegral_Ioc_sq {b : ℝ} (hb : 0 ≤ b) :
    ∫⁻ x in Set.Ioc 0 b, ENNReal.ofReal (x ^ 2) = ENNReal.ofReal (b ^ 3 / 3) := by
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((continuous_pow 2).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (ae_of_all _ fun _ ↦ sq_nonneg _), ← intervalIntegral.integral_of_le hb, integral_pow]
  norm_num

private lemma setLIntegral_Ioc_max_sub {τ b : ℝ} (hτ : 0 ≤ τ) (hb : 0 ≤ b) :
    ∫⁻ x in Set.Ioc 0 b, ENNReal.ofReal (max (x - τ) 0) =
      ENNReal.ofReal (max (b - τ) 0 ^ 2 / 2) := by
  have hcont : Continuous fun x : ℝ ↦ max (x - τ) 0 :=
    (continuous_id.sub continuous_const).max continuous_const
  rw [← ofReal_integral_eq_lintegral_ofReal
      (hcont.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (ae_of_all _ fun _ ↦ le_max_right _ _), ← intervalIntegral.integral_of_le hb]
  by_cases h : b ≤ τ
  · rw [max_eq_right (sub_nonpos.mpr h), zero_pow two_ne_zero, zero_div,
      intervalIntegral.integral_congr fun x hx ↦
        max_eq_right (by rw [Set.uIcc_of_le hb] at hx; linarith [hx.2]),
      intervalIntegral.integral_zero]
  · have hbt : τ < b := lt_of_not_ge h
    rw [max_eq_left (sub_nonneg.mpr hbt.le), ← intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable 0 τ) (hcont.intervalIntegrable τ b),
      intervalIntegral.integral_congr fun x hx ↦
        max_eq_right (by rw [Set.uIcc_of_le hτ] at hx; linarith [hx.2]),
      intervalIntegral.integral_zero, zero_add, intervalIntegral.integral_congr
        (show ∀ x ∈ Set.uIcc τ b, max (x - τ) 0 = id (x - τ) from fun x hx ↦ max_eq_left
          (by rw [Set.uIcc_of_le hbt.le] at hx; linarith [hx.1])),
      intervalIntegral.integral_comp_sub_right id τ, sub_self]
    simp only [id_eq, integral_id]; norm_num

private lemma lintegral_even_mul_Ioi {g : ℝ → ℝ} (f : ℝ → ℝ≥0∞) (heven : ∀ x, f (-x) = f x) :
    ∫⁻ x, f x * ENNReal.ofReal (g |x|) ∂volume =
      2 * ∫⁻ x in Set.Ioi (0 : ℝ), f x * ENNReal.ofReal (g x) := by
  have hneg : ∫⁻ x in Set.Iio (0 : ℝ), f x * ENNReal.ofReal (g |x|) =
      ∫⁻ x in Set.Ioi (0 : ℝ), f x * ENNReal.ofReal (g x) := by
    rw [← lintegral_indicator measurableSet_Iio, ← lintegral_neg_eq_self,
      ← lintegral_indicator measurableSet_Ioi]; congr 1; ext x; by_cases hx : 0 < x
    · simp [hx, Set.mem_Iio, heven x, abs_of_pos hx]
    · simp [hx, Set.mem_Iio, show ¬ (-x < 0) by linarith]
  rw [← lintegral_add_compl _ measurableSet_Ioi, show (Set.Ioi (0 : ℝ))ᶜ = Set.Iio 0 ∪ {0} by
      ext x; simp [le_iff_lt_or_eq], lintegral_union (measurableSet_singleton 0)
      (Set.disjoint_left.mpr fun x h1 h2 ↦ (Set.mem_Iio.mp h1).ne h2),
    setLIntegral_measure_zero {0} _ (by simp), add_zero, hneg,
    setLIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ by rw [abs_of_pos hx]), ← two_mul]

private lemma cvar_ru_unimodal_bound {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_lp : MemLp (id : ℝ → ℝ) 2 ν) (hs : ∫ t, t ^ 2 ∂ν = 1) (hsym : ν.map Neg.neg = ν)
    (hconc : ConcaveOn ℝ (Set.Ici 0) (cdf ν)) {τ c₀ c₂ : ℝ} (hτ : 0 ≤ τ)
    (hc₀ : 0 ≤ c₀) (hc₂ : 0 ≤ c₂)
    (hpoly : ∀ b : ℝ, 0 ≤ b → max (b - τ) 0 ^ 2 / 2 ≤ 2 * c₀ * b + 2 * c₂ * b ^ 3) :
    ∫ x, max (x - τ) 0 ∂ν ≤ c₀ + 3 * c₂ := by
  obtain ⟨a₀, g, _, _, _, hg_anti, hg_meas, hν_eq⟩ :=
    exists_dirac_add_withDensity_of_symmetric_unimodal hsym hconc
  let ρ : Measure ℝ := volume.withDensity (fun x ↦ ENNReal.ofReal (g |x|))
  have hρ_le : ρ ≤ ν := Measure.le_iff.mpr fun s _ ↦ by rw [hν_eq]; exact le_add_self
  have hdir_le : ENNReal.ofReal a₀ • Measure.dirac 0 ≤ ν :=
    Measure.le_iff.mpr fun s _ ↦ by rw [hν_eq]; exact le_self_add
  have _ : IsFiniteMeasure ρ := isFiniteMeasure_of_le ν hρ_le
  have hdens_m : Measurable (fun x : ℝ ↦ ENNReal.ofReal (g |x|)) :=
    ENNReal.continuous_ofReal.measurable.comp (hg_meas.comp continuous_abs.measurable)
  have hρ_lint {f : ℝ → ℝ} (hfm : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hfi : Integrable f ν)
      (hfz : f 0 = 0) : ENNReal.ofReal (∫ x, f x ∂ν) =
        ∫⁻ x, ENNReal.ofReal (f x) * ENNReal.ofReal (g |x|) ∂volume := by
    rw [show ∫ x, f x ∂ν = ∫ x, f x ∂ρ by
        rw [hν_eq, integral_add_measure (hfi.mono_measure hdir_le) (hfi.mono_measure hρ_le),
          integral_smul_measure, integral_dirac, hfz, smul_zero, zero_add],
      ofReal_integral_eq_lintegral_ofReal (hfi.mono_measure hρ_le) (ae_of_all _ hf0)]
    dsimp only [ρ]; rw [lintegral_withDensity_eq_lintegral_mul volume hdens_m
      (show Measurable (fun x : ℝ ↦ ENNReal.ofReal (f x)) from
        ENNReal.continuous_ofReal.measurable.comp hfm)]
    simp_rw [Pi.mul_apply, mul_comm]
  have hmax_eq : ENNReal.ofReal (∫ x, max (x - τ) 0 ∂ν) =
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (max (x - τ) 0) * ENNReal.ofReal (g x) := by
    rw [hρ_lint (f := fun x : ℝ ↦ max (x - τ) 0) (by fun_prop) (fun _ ↦ le_max_right _ _)
        ((hν_lp.integrable one_le_two).sub (integrable_const τ)).pos_part
        (max_eq_right (sub_nonpos.mpr hτ)),
      ← lintegral_add_compl _ (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))),
      (setLIntegral_eq_zero_iff' (measurableSet_Ioi : MeasurableSet (Set.Ioi (0 : ℝ))).compl
        (by fun_prop)).mpr (ae_of_all _ fun x hx ↦ by
        rw [Set.mem_compl_iff, Set.mem_Ioi, not_lt] at hx
        rw [max_eq_right (by linarith), ENNReal.ofReal_zero, zero_mul]), add_zero]
    exact setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by rw [abs_of_pos hx]
  have hsq_eq : ENNReal.ofReal (1 / 2) =
      ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (x ^ 2) * ENNReal.ofReal (g x) := by
    have h2 := hρ_lint (f := fun x : ℝ ↦ x ^ 2) (by fun_prop) (fun _ ↦ sq_nonneg _)
      hν_lp.integrable_sq (zero_pow two_ne_zero)
    rw [hs, lintegral_even_mul_Ioi (fun x ↦ ENNReal.ofReal (x ^ 2)) (fun _ ↦ by rw [neg_sq])] at h2
    exact (ENNReal.mul_right_inj two_ne_zero (by norm_num)).mp (by
      rw [← h2, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
      norm_num)
  have h1_le : ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (g x) ≤ ENNReal.ofReal (1 / 2) := by
    have hρu : ρ Set.univ ≤ 1 := by simpa only [measure_univ] using hρ_le Set.univ
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      show ∫⁻ x, ENNReal.ofReal (g |x|) = 2 * ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (g x) by
        simpa only [one_mul] using
          lintegral_even_mul_Ioi (fun _ ↦ (1 : ℝ≥0∞)) (fun _ ↦ rfl) (g := g)] at hρu
    exact (ENNReal.mul_le_mul_iff_right two_ne_zero (by norm_num)).mp (hρu.trans_eq (by
      rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul zero_le_two]
      norm_num))
  let K : ℝ × ℝ → ℝ≥0∞ := fun p ↦ if p.1 < g p.2 then 1 else 0
  have hK_meas : Measurable K := Measurable.ite
    (measurableSet_lt measurable_fst (hg_meas.comp measurable_snd))
    measurable_const measurable_const
  let Sy : ℝ → Set ℝ := fun y ↦ Set.Ioi (0 : ℝ) ∩ g ⁻¹' Set.Ioi y
  let b : ℝ → ℝ := fun y ↦ (∫⁻ x in Set.Ioi (0 : ℝ), K (y, x)).toReal
  have hSy_int (φ : ℝ → ℝ≥0∞) (y : ℝ) :
      ∫⁻ x in Set.Ioi (0 : ℝ), φ x * K (y, x) = ∫⁻ x in Sy y, φ x := by
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator
      (measurableSet_Ioi.inter (hg_meas (measurableSet_Ioi : MeasurableSet (Set.Ioi y))))]
    congr 1; ext x; by_cases hx : 0 < x <;> by_cases hy : y < g x <;> simp [K, hx, hy]
  have hb_vol (y : ℝ) (hy : 0 < y) : volume (Sy y) = ENNReal.ofReal (b y) := by
    have hSy_eq : ∫⁻ x in Set.Ioi (0 : ℝ), K (y, x) = volume (Sy y) := by
      simpa using hSy_int (fun _ ↦ 1) y
    have hmk : ENNReal.ofReal y * volume (Sy y) ≤
        ∫⁻ x in Set.Ioi (0 : ℝ), ENNReal.ofReal (g x) := by
      rw [← hSy_eq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono' measurableSet_Ioi fun x _ ↦ ?_
      dsimp [K]; split_ifs with h
      exacts [by rw [mul_one]; exact ENNReal.ofReal_le_ofReal h.le, by rw [mul_zero]; exact bot_le]
    have hfin : volume (Sy y) ≠ ⊤ := fun htop ↦ by
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hy).ne'] at hmk
      exact not_lt_of_ge (hmk.trans h1_le) ENNReal.ofReal_lt_top
    dsimp [b]; rw [hSy_eq, ENNReal.ofReal_toReal hfin]
  have hton (φ : ℝ → ℝ≥0∞) (hφ : Measurable φ) :
      ∫⁻ x in Set.Ioi (0 : ℝ), φ x * ENNReal.ofReal (g x) =
        ∫⁻ y in Set.Ioi (0 : ℝ), ∫⁻ x in Set.Ioc 0 (b y), φ x := by
    have hKy (x : ℝ) : Measurable (fun y : ℝ ↦ K (y, x)) :=
      hK_meas.comp (measurable_id.prodMk measurable_const)
    have hgx (x : ℝ) : ENNReal.ofReal (g x) = ∫⁻ y in Set.Ioi (0 : ℝ), K (y, x) := by
      rw [← lintegral_indicator measurableSet_Ioi, show (Set.Ioi (0 : ℝ)).indicator
          (fun y ↦ K (y, x)) = (Set.Ioo (0 : ℝ) (g x)).indicator (1 : ℝ → ℝ≥0∞) by
          ext y; by_cases hy0 : 0 < y <;> by_cases hyg : y < g x <;> simp [K, hy0, hyg],
        lintegral_indicator_one measurableSet_Ioo, Real.volume_Ioo, sub_zero]
    simp_rw [show ∀ x : ℝ, φ x * ENNReal.ofReal (g x) = ∫⁻ y in Set.Ioi (0 : ℝ), φ x * K (y, x)
      by intro x; rw [hgx x, ← lintegral_const_mul _ (hKy x)]]
    rw [lintegral_lintegral_swap (f := fun x y ↦ φ x * K (y, x))
      ((hφ.comp measurable_fst).mul (hK_meas.comp (measurable_snd.prodMk measurable_fst))
        |>.aemeasurable)]
    refine setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
      rw [hSy_int]
      have hs1 : Set.Ioo 0 (b y) ⊆ Sy y := fun x₁ hx₁ ↦ ⟨hx₁.1, by_contra fun hnot ↦ by
        have hvol := (hb_vol y hy).symm.trans_le (measure_mono (show Sy y ⊆ Set.Ioc 0 x₁ from
          fun x hx ↦ ⟨hx.1, le_of_not_gt fun hgt ↦
            hx.2.not_ge ((hg_anti hx₁.1 hx.1 hgt.le).trans (not_lt.mp hnot))⟩))
        rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_le_ofReal_iff hx₁.1.le] at hvol
        exact hx₁.2.not_ge hvol⟩
      have hs2 : Sy y ⊆ Set.Ioc 0 (b y) := fun x hx ↦ ⟨hx.1, le_of_not_gt fun hgt ↦ by
        have hvol := (measure_mono (show Set.Ioc 0 x ⊆ Sy y from
          fun u hu ↦ ⟨hu.1, hx.2.trans_le (hg_anti hu.1 hx.1 hu.2)⟩)).trans_eq (hb_vol y hy)
        rw [Real.volume_Ioc, sub_zero, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hvol
        exact hgt.not_ge hvol⟩
      refine le_antisymm (lintegral_mono' (Measure.restrict_mono hs2 le_rfl) le_rfl) ?_
      rw [← setLIntegral_congr Ioo_ae_eq_Ioc]
      exact lintegral_mono' (Measure.restrict_mono hs1 le_rfl) le_rfl
  have hb1 : ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (b y) ≤ ENNReal.ofReal (1 / 2) := by
    have h := (hton (fun _ ↦ 1) measurable_const).symm
    simp only [one_mul, setLIntegral_const, Real.volume_Ioc, sub_zero] at h; exact h ▸ h1_le
  have hb3 : ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (b y ^ 3 / 3) = ENNReal.ofReal (1 / 2) := by
    have h := hton (fun x ↦ ENNReal.ofReal (x ^ 2)) (by fun_prop); rw [← hsq_eq] at h; rw [h]
    exact setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦
      (setLIntegral_Ioc_sq (b := b y) ENNReal.toReal_nonneg).symm
  have hbmax : ENNReal.ofReal (∫ x, max (x - τ) 0 ∂ν) =
      ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (max (b y - τ) 0 ^ 2 / 2) := by
    have h := hton (fun x ↦ ENNReal.ofReal (max (x - τ) 0)) (by fun_prop)
    rw [← hmax_eq] at h; rw [h]
    exact setLIntegral_congr_fun measurableSet_Ioi fun y _ ↦
      setLIntegral_Ioc_max_sub (b := b y) hτ ENNReal.toReal_nonneg
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
  have hle : ∫⁻ y in Set.Ioi (0 : ℝ), ENNReal.ofReal (max (b y - τ) 0 ^ 2 / 2) ≤
      ∫⁻ y in Set.Ioi (0 : ℝ), (ENNReal.ofReal (2 * c₀) * ENNReal.ofReal (b y) +
        ENNReal.ofReal (6 * c₂) * ENNReal.ofReal (b y ^ 3 / 3)) :=
    setLIntegral_mono' measurableSet_Ioi fun y _ ↦ by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by linarith [hpoly (b y) ENNReal.toReal_nonneg])
  rw [← hbmax, lintegral_add_left (by fun_prop), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hb3] at hle
  refine hle.trans ((by gcongr : _ ≤ ENNReal.ofReal (2 * c₀) * ENNReal.ofReal (1 / 2) +
    ENNReal.ofReal (6 * c₂) * ENNReal.ofReal (1 / 2)).trans_eq ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring

private lemma cvar_upper_sym_unimodal_le_half {Q : Measure (EuclideanSpace ℝ (Fin n))}
    (hQ : IsSymmetricLinearUnimodal Q) {v : EuclideanSpace ℝ (Fin n)}
    (hm : ∫ x, ⟪v, x⟫ ∂Q = 0) (hs : ∫ x, ⟪v, x⟫ ^ 2 ∂Q = 1) {t : ℝ} (ht0 : 0 < t)
    (ht1 : t ≤ 1 / 2) :
    ∫ u in Set.Ioo (1 - t) 1, (Q.map (fun x ↦ ⟪v, x⟫)).quantile u ≤
      if t ≤ 1 / 3 then 2 * Real.sqrt t / 3 else Real.sqrt 3 * t * (1 - t) := by
  have _ := hQ.mem_M2.1; obtain ⟨_, hlp, _, hs'⟩ := mem_M2_proj_moments hQ.mem_M2 v hm hs
  obtain ⟨hsym, _, hconc⟩ := proj_unimodal_of_symmetricLinearUnimodal hQ v hm
  have hv_int : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪v, x⟫) Q :=
    ((innerSL ℝ v).comp_memLp' hQ.mem_M2.2).integrable one_le_two
  have hru_ν (τ : ℝ) : ∫ u in Set.Ioo (1 - t) 1, (Q.map (fun x ↦ ⟪v, x⟫)).quantile u ≤
      t * τ + ∫ x, max (x - τ) 0 ∂(Q.map (fun x ↦ ⟪v, x⟫)) := by
    have h1 := mul_le_mul_of_nonneg_left
      ((isLeast_cvarRiskFamily_ru ⟨ht0, by linarith⟩ Q hv_int).2 ⟨τ, rfl⟩) ht0.le
    rwa [cvarRiskFamily_apply, mul_add, ← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul,
      ← mul_assoc, mul_inv_cancel₀ ht0.ne', one_mul, ← integral_map (f := fun y : ℝ ↦ max (y - τ) 0)
        (by fun_prop : Measurable fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪v, x⟫).aemeasurable
        (Continuous.aestronglyMeasurable (by fun_prop))] at h1
  split_ifs with ht13
  · set τ := (3 * Real.sqrt t)⁻¹
    have hτ : 0 < τ := inv_pos.mpr (mul_pos (by norm_num) (Real.sqrt_pos.mpr ht0))
    have hbd := cvar_ru_unimodal_bound hlp hs' hsym hconc hτ.le (c₀ := 0) (c₂ := 1 / (27 * τ))
      le_rfl (by positivity) (fun b hb ↦ (poly_ineq_le_third hτ hb).trans_eq (by ring))
    have hid : t * τ + (0 + 3 * (1 / (27 * τ))) = 2 * Real.sqrt t / 3 := by
      dsimp [τ]; field_simp [(Real.sqrt_pos.mpr ht0).ne']; nlinarith [Real.sq_sqrt ht0.le]
    linarith [hru_ν τ]
  · set τ := Real.sqrt 3 * (1 - 2 * t)
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hs3_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hτ0 : 0 ≤ τ := mul_nonneg hs3.le (by linarith)
    have hτ1 : 3 * τ < Real.sqrt 3 := by dsimp [τ]; nlinarith [lt_of_not_ge ht13]
    set c₀ := (3 - 4 * Real.sqrt 3 * τ + 3 * τ ^ 2) / (8 * Real.sqrt 3)
    set c₂ := (3 - τ ^ 2) / (24 * Real.sqrt 3)
    have hc₀ : 0 ≤ c₀ := div_nonneg (by
      rw [show 3 - 4 * Real.sqrt 3 * τ + 3 * τ ^ 2 =
        (Real.sqrt 3 - τ) * (Real.sqrt 3 - 3 * τ) by nlinarith [hs3_sq]]
      exact mul_nonneg (by linarith) (by linarith)) (by positivity)
    have hc₂ : 0 ≤ c₂ := div_nonneg (by nlinarith [hs3_sq]) (by positivity)
    have hbd := cvar_ru_unimodal_bound hlp hs' hsym hconc hτ0 hc₀ hc₂
      (fun b hb ↦ (poly_ineq_gt_third hτ0 hτ1 hb).trans_eq (by dsimp [c₀, c₂]; ring))
    have hid : t * τ + (c₀ + 3 * c₂) = Real.sqrt 3 * t * (1 - t) := by
      dsimp [c₀, c₂, τ]; field_simp [hs3.ne']; nlinarith [hs3_sq]
    linarith [hru_ν τ]

/-- **Proposition 8 (`proposition:CVaR`, Part (iii)) — Intrinsic formula**:
for `β ∈ (0, 1)` and `n ≥ 1`,
`intrinsicStandardRiskCoeff {Q | IsSymmetricLinearUnimodal Q} (cvarRiskFamily β) =
if β ≤ 1 / 3 then 2 / (3 * √β) else if β ≤ 2 / 3 then √3 * (1 - β)
else 2 * √(1 - β) / (3 * β)`. -/
theorem intrinsicStandardRiskCoeff_cvar_symmetricLinearUnimodal [NeZero n]
    {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    intrinsicStandardRiskCoeff
        {Q : Measure (EuclideanSpace ℝ (Fin n)) | IsSymmetricLinearUnimodal Q}
        (cvarRiskFamily β) =
      if β ≤ 1 / 3 then 2 / (3 * Real.sqrt β)
      else if β ≤ 2 / 3 then Real.sqrt 3 * (1 - β)
      else 2 * Real.sqrt (1 - β) / (3 * β) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2; set t := min β (1 - β)
  have ht0 : 0 < t := lt_min hβ.1 h1β
  have ht12 : t ≤ 1 / 2 := by
    dsimp [t]; rcases le_total β (1 - β) with h | h <;> simp [h] <;> linarith
  have hmatch : β⁻¹ * (if t ≤ 1 / 3 then 2 * Real.sqrt t / 3 else Real.sqrt 3 * t * (1 - t)) =
      if β ≤ 1 / 3 then 2 / (3 * Real.sqrt β)
      else if β ≤ 2 / 3 then Real.sqrt 3 * (1 - β) else 2 * Real.sqrt (1 - β) / (3 * β) := by
    rcases le_total β (1 - β) with h | h
    · rw [show t = β from min_eq_left h]; split_ifs
      · field_simp [hβ.1.ne', (Real.sqrt_pos.mpr hβ.1).ne']; rw [Real.sq_sqrt hβ.1.le]
      · field_simp [hβ.1.ne']
      · linarith
    · rw [show t = 1 - β from min_eq_right h]; split_ifs
      all_goals try linarith
      · rw [show β = 2 / 3 by linarith]; norm_num [one_div, Real.sqrt_inv]
        field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)).ne']
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      · ring
      · field_simp [hβ.1.ne']; ring
  have hub : ∀ val ∈ intrinsicStandardRiskSet
      {Q : Measure (EuclideanSpace ℝ (Fin n)) | IsSymmetricLinearUnimodal Q} (cvarRiskFamily β),
      val ≤ if β ≤ 1 / 3 then 2 / (3 * Real.sqrt β)
        else if β ≤ 2 / 3 then Real.sqrt 3 * (1 - β) else 2 * Real.sqrt (1 - β) / (3 * β) := by
    rintro _ ⟨Q, v, hQ, hm, hs, rfl⟩
    obtain ⟨_, hlp, hm', _⟩ := mem_M2_proj_moments hQ.mem_M2 v hm hs
    obtain ⟨hsym, _, _⟩ := proj_unimodal_of_symmetricLinearUnimodal hQ v hm
    rw [cvarRiskFamily_apply, setIntegral_quantile_Ioo_min (hlp.integrable one_le_two) hm' hsym hβ,
      ← hmatch]
    exact mul_le_mul_of_nonneg_left (cvar_upper_sym_unimodal_le_half hQ hm hs ht0 ht12)
      (inv_nonneg.mpr hβ.1.le)
  set q := min 1 (3 * t)
  have htq : t ≤ q / 2 := by
    dsimp [q]; rcases le_total 1 (3 * t) with h | h <;> simp [h] <;> linarith
  have hq0 : 0 < q := lt_min one_pos (by positivity); have hq1 : q ≤ 1 := min_le_left 1 (3 * t)
  obtain ⟨_, hlp, hm, hs, hsym, hconv, hconc⟩ := symUnifMix_props hq0 hq1
  have hmem := mem_intrinsic_embedE0
    {Q : Measure (EuclideanSpace ℝ (Fin n)) | IsSymmetricLinearUnimodal Q}
    (cvarRiskFamily β) (embedE0_mem_symmUnimodal (n := n) hlp hsym hconv hconc) hm hs
  rw [cvarRiskFamily_apply, embedE0_map_inner,
    setIntegral_quantile_Ioo_min (hlp.integrable one_le_two) hm hsym hβ,
    symUnifMix_setIntegral_Ioo hq0 hq1 ht0 htq] at hmem
  have hval : β⁻¹ * (Real.sqrt (3 / q) / q * (t * (q - t))) =
      if β ≤ 1 / 3 then 2 / (3 * Real.sqrt β)
      else if β ≤ 2 / 3 then Real.sqrt 3 * (1 - β) else 2 * Real.sqrt (1 - β) / (3 * β) := by
    rw [← hmatch]; by_cases ht13 : t ≤ 1 / 3
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht13 h, show q = 3 * t from min_eq_right (by linarith),
        show (3 : ℝ) / (3 * t) = 1 / t by field_simp [ht0.ne'], Real.sqrt_div zero_le_one,
        Real.sqrt_one]
      field_simp [ht0.ne', (Real.sqrt_pos.mpr ht0).ne']; rw [Real.sq_sqrt ht0.le]; ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht13, show q = 1 from min_eq_left (by linarith),
        div_one, div_one]; ring
  rw [hval] at hmem; exact le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨_, hub⟩ hmem)

/-- **Proposition 8 (`proposition:CVaR`, Part (iii)) — Parameter-dependent form**. -/
theorem standardRiskCoeff_cvar_symmetricLinearUnimodal {β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    (μ : EuclideanSpace ℝ (Fin n)) {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef)
    {w : EuclideanSpace ℝ (Fin n)} (hw : 0 < ⟪w, S₀.toEuclideanLin w⟫) :
    standardRiskCoeff {Q : Measure (EuclideanSpace ℝ (Fin n)) | IsSymmetricLinearUnimodal Q}
        (cvarRiskFamily β) μ S₀ w =
      if β ≤ 1 / 3 then 2 / (3 * Real.sqrt β)
      else if β ≤ 2 / 3 then Real.sqrt 3 * (1 - β) else 2 * Real.sqrt (1 - β) / (3 * β) := by
  have _ : NeZero n := neZero_of_inner_pos hw
  obtain ⟨_, hlp, hm, hs, hsym, hconv, hconc⟩ := symUnifMix_props one_pos le_rfl
  rw [standardRiskCoeff_eq_intrinsic (isStableAmbiguitySet_symmetricLinearUnimodal n)
      ⟨embedE0 (symUnifMix 1), embedE0_mem_symmUnimodal (n := n) hlp hsym hconv hconc,
        embedE0_covMatrix_ne_zero hlp hm hs⟩
      (isLawInvariantFamily_cvarRiskFamily β _) μ hS₀ hw,
    intrinsicStandardRiskCoeff_cvar_symmetricLinearUnimodal hβ]

private lemma gaussian_proj_eq_std {Q : Measure (EuclideanSpace ℝ (Fin n))}
    (hQ : Q ∈ gaussianAmbiguitySet n) {v : EuclideanSpace ℝ (Fin n)}
    (hm : ∫ x, ⟪v, x⟫ ∂Q = 0) (hs : ∫ x, ⟪v, x⟫ ^ 2 ∂Q = 1) :
    Q.map (fun x ↦ ⟪v, x⟫) = gaussianReal 0 1 := by
  rcases hQ with ⟨μ, S₀, hS₀, rfl⟩
  have hQM2 := (isStableAmbiguitySet_gaussianAmbiguitySet n).subset_M2 ⟨μ, S₀, hS₀, rfl⟩
  have hvm : ⟪v, μ⟫ = 0 := by
    rw [← integral_id_multivariateGaussian (μ := μ) (S := S₀),
      ← integral_inner_eq_of_mem_M2 hQM2 v, hm]
  have hvs : ⟪v, S₀.toEuclideanLin v⟫ = 1 := by
    have h1 := integral_inner_sub_sq_eq_of_mem_M2 hQM2 v
    rw [integral_id_multivariateGaussian, TauCeti.Probability.covMatrix_multivariateGaussian μ hS₀,
      show (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪v, x - μ⟫ ^ 2) = fun x ↦ ⟪v, x⟫ ^ 2 by
        ext x; rw [inner_sub_right, hvm, sub_zero], hs] at h1
    exact h1.symm
  rw [TauCeti.Probability.map_inner_multivariateGaussian μ v hS₀, hvm]
  exact congrArg (gaussianReal 0) (Subtype.ext (by simp [hvs]))

private lemma stdGaussian_witness [NeZero n] :
    multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1 ∈ gaussianAmbiguitySet n ∧
      ∫ x, ⟪(unitBasisE0 (n := n)), x⟫ ∂multivariateGaussian 0 1 = 0 ∧
      ∫ x, ⟪(unitBasisE0 (n := n)), x⟫ ^ 2 ∂multivariateGaussian 0 1 = 1 ∧
      TauCeti.covMatrix (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1) ≠ 0 := by
  have hmem : multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1 ∈ gaussianAmbiguitySet n :=
    ⟨0, 1, Matrix.PosSemidef.one, rfl⟩
  have hQM2 := (isStableAmbiguitySet_gaussianAmbiguitySet n).subset_M2 hmem
  have hcov : TauCeti.covMatrix (multivariateGaussian (0 : EuclideanSpace ℝ (Fin n)) 1) = 1 :=
    TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one
  have h1 := integral_inner_sub_sq_eq_of_mem_M2 hQM2 unitBasisE0
  rw [integral_id_multivariateGaussian, hcov, Matrix.toLpLin_one, LinearMap.id_apply] at h1
  simp only [sub_zero, inner_unitBasisE0_self] at h1
  exact ⟨hmem, by rw [integral_inner_eq_of_mem_M2 hQM2 unitBasisE0,
    integral_id_multivariateGaussian, inner_zero_right], h1, by rw [hcov]; exact one_ne_zero⟩

private lemma setIntegral_Ioo_quantile_gaussianReal {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    ∫ u in Set.Ioo (1 - β) 1, (gaussianReal 0 1).quantile u =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((gaussianReal 0 1).quantile (1 - β)) ^ 2 / 2) := by
  let μ : Measure ℝ := gaussianReal 0 1; let z : ℝ := μ.quantile (1 - β)
  have hcdf_z : cdf μ z = 1 - β := Measure.cdf_quantile μ (continuous_iff_continuousAt.mpr fun x ↦
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt)
    (sub_pos.mpr hβ.2) (sub_lt_self 1 hβ.1)
  have hq_iff (u : ℝ) (hu : u ∈ Set.Ioo (0 : ℝ) 1) : μ.quantile u ∈ Set.Ioi z ↔
      u ∈ Set.Ioo (1 - β) 1 := by
    change z < μ.quantile u ↔ 1 - β < u ∧ u < 1
    rw [Measure.lt_quantile_iff μ hu.1 hu.2, hcdf_z]; exact ⟨fun h ↦ ⟨h, hu.2⟩, fun h ↦ h.1⟩
  have hlink : ∫ u in Set.Ioo (1 - β) 1, μ.quantile u = ∫ x in Set.Ioi z, x ∂μ := by
    conv_rhs =>
      rw [← integral_indicator measurableSet_Ioi, ← (Measure.measurePreserving_quantile μ).map_eq,
        integral_map (Measure.measurable_quantile μ).aemeasurable
          ((by fun_prop : Measurable fun x : ℝ ↦ x).indicator
            measurableSet_Ioi).aestronglyMeasurable]
    have hcongr : ∀ u ∈ Set.Ioo (0 : ℝ) 1, (Set.Ioi z).indicator (fun x : ℝ ↦ x) (μ.quantile u) =
        (Set.Ioo (1 - β) 1).indicator μ.quantile u := fun u hu ↦ by
      by_cases h : u ∈ Set.Ioo (1 - β) 1
      · rw [Set.indicator_of_mem ((hq_iff u hu).mpr h), Set.indicator_of_mem h]
      · rw [Set.indicator_of_notMem (fun h' ↦ h ((hq_iff u hu).mp h')), Set.indicator_of_notMem h]
    rw [setIntegral_congr_fun measurableSet_Ioo hcongr, setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo (sub_pos.mpr hβ.2).le le_rfl)]
  have hint_pdf : Integrable (fun x : ℝ ↦ x * gaussianPDFReal 0 1 x) := by
    simpa only [smul_eq_mul, id_eq, mul_comm] using
      (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
        (μ := 0) (v := 1) one_ne_zero (g := id)).mp ((memLp_id_gaussianReal 1).integrable le_rfl)
  have hwith : ∫ x in Set.Ioi z, x ∂μ = ∫ x in Set.Ioi z, x * gaussianPDFReal 0 1 x := by
    dsimp [μ]; rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      setIntegral_withDensity_eq_setIntegral_toReal_smul (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top) _ measurableSet_Ioi]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by
      rw [toReal_gaussianPDF, smul_eq_mul, mul_comm]
  let F : ℝ → ℝ := fun x ↦ -(Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)
  have hderiv (x : ℝ) : HasDerivAt F (x * gaussianPDFReal 0 1 x) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x := by
      convert ((hasDerivAt_pow 2 x).neg.div_const 2) using 1; ring
    convert (h1.exp.const_mul (-(Real.sqrt (2 * Real.pi))⁻¹)) using 1
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, show -(x ^ 2 / 2) = -x ^ 2 / 2 by ring]; ring
  have hlim : Tendsto F atTop (𝓝 0) := by
    simpa [F, mul_zero] using (Real.tendsto_exp_atBot.comp <| (tendsto_neg_atTop_atBot.comp
      ((tendsto_pow_atTop two_ne_zero).atTop_div_const two_pos)).congr fun x ↦ by dsimp; ring
      ).const_mul (-(Real.sqrt (2 * Real.pi))⁻¹)
  rw [hlink, hwith, integral_Ioi_of_hasDerivAt_of_tendsto' (a := z) (fun x _ ↦ hderiv x)
    hint_pdf.integrableOn hlim]; dsimp [F]; ring

/-- **Proposition 8 (`proposition:CVaR`, Part (iv)) — Intrinsic formula**:
for `β ∈ (0, 1)` and `n ≥ 1`,
`intrinsicStandardRiskCoeff (gaussianAmbiguitySet n) (cvarRiskFamily β) =
(√(2π) * β)⁻¹ * exp (-((gaussianReal 0 1).quantile (1 - β)) ^ 2 / 2)`. -/
theorem intrinsicStandardRiskCoeff_cvar_gaussian [NeZero n] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    intrinsicStandardRiskCoeff (gaussianAmbiguitySet n) (cvarRiskFamily β) =
      (Real.sqrt (2 * Real.pi) * β)⁻¹ *
        Real.exp (-((gaussianReal 0 1).quantile (1 - β)) ^ 2 / 2) := by
  obtain ⟨hmem, hm0, hs0, _⟩ := stdGaussian_witness (n := n)
  have hval {Q : Measure (EuclideanSpace ℝ (Fin n))} {v : EuclideanSpace ℝ (Fin n)}
      (hQ : Q ∈ gaussianAmbiguitySet n) (hm : ∫ x, ⟪v, x⟫ ∂Q = 0)
      (hs : ∫ x, ⟪v, x⟫ ^ 2 ∂Q = 1) :
      cvarRiskFamily β Q (fun x ↦ ⟪v, x⟫) = (Real.sqrt (2 * Real.pi) * β)⁻¹ *
        Real.exp (-((gaussianReal 0 1).quantile (1 - β)) ^ 2 / 2) := by
    rw [cvarRiskFamily_apply, gaussian_proj_eq_std hQ hm hs,
      setIntegral_Ioo_quantile_gaussianReal hβ, _root_.mul_inv_rev]; ring
  have hset : intrinsicStandardRiskSet (gaussianAmbiguitySet n) (cvarRiskFamily β) =
      {(Real.sqrt (2 * Real.pi) * β)⁻¹ *
        Real.exp (-((gaussianReal 0 1).quantile (1 - β)) ^ 2 / 2)} := by
    ext val; simp only [mem_intrinsicStandardRiskSet_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨Q, v, hQ, hm, hs, h⟩ ↦ h ▸ hval hQ hm hs,
      fun h ↦ ⟨multivariateGaussian 0 1, unitBasisE0, hmem, hm0, hs0, h ▸ (hval hmem hm0 hs0).symm⟩⟩
  rw [intrinsicStandardRiskCoeff_def, hset, csSup_singleton]

/-- **Proposition 8 (`proposition:CVaR`, Part (iv)) — Parameter-dependent form**. -/
theorem standardRiskCoeff_cvar_gaussian {β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    (μ : EuclideanSpace ℝ (Fin n)) {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef)
    {w : EuclideanSpace ℝ (Fin n)} (hw : 0 < ⟪w, S₀.toEuclideanLin w⟫) :
    standardRiskCoeff (gaussianAmbiguitySet n) (cvarRiskFamily β) μ S₀ w =
      (Real.sqrt (2 * Real.pi) * β)⁻¹ *
        Real.exp (-((gaussianReal 0 1).quantile (1 - β)) ^ 2 / 2) := by
  have _ : NeZero n := neZero_of_inner_pos hw
  obtain ⟨hmem, _, _, hcov⟩ := stdGaussian_witness (n := n)
  rw [standardRiskCoeff_eq_intrinsic (isStableAmbiguitySet_gaussianAmbiguitySet n)
      ⟨_, hmem, hcov⟩ (isLawInvariantFamily_cvarRiskFamily β _) μ hS₀ hw,
    intrinsicStandardRiskCoeff_cvar_gaussian hβ]

private lemma bddAbove_intrinsicStandardRiskSet_cvar
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hS : S ⊆ M2 n)
    {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) :
    BddAbove (intrinsicStandardRiskSet S (cvarRiskFamily β)) :=
  ⟨Real.sqrt ((1 - β) / β), by
    rintro _ ⟨Q, v, hQ, hm, hs, rfl⟩
    obtain ⟨_, hlp, hm', hs'⟩ := mem_M2_proj_moments (hS hQ) v hm hs
    rw [cvarRiskFamily_apply]; exact cvar_upper_M2 hlp hm' hs' hβ⟩

/-- **Proposition 5 (`prop:alpha:positive`) instantiated for `cvarRiskFamily β`**: for `β ∈ (0, 1)`,
any structural ambiguity set `S` containing a symmetric distribution `Q₀` with
`(TauCeti.covMatrix Q₀).PosDef`, and any `(μ, S₀, w)` with `S₀.PosSemidef`,
`0 ≤ standardRiskCoeff S (cvarRiskFamily β) μ S₀ w`. -/
theorem standardRiskCoeff_nonneg_cvar_of_structural
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hS : IsStructuralAmbiguitySet S)
    {β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    (hQsym : ∃ Q₀ ∈ S, IsSymmetricDist Q₀ ∧ (TauCeti.covMatrix Q₀).PosDef)
    (μ : EuclideanSpace ℝ (Fin n)) {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef)
    (w : EuclideanSpace ℝ (Fin n)) :
    0 ≤ standardRiskCoeff S (cvarRiskFamily β) μ S₀ w := by
  refine standardRiskCoeff_nonneg_of_coherent hS (isLawInvariantFamily_cvarRiskFamily β (M2 n))
    (fun Q hQ ↦ have _ := (hS.mem_M2 hQ).1; isCoherentRisk_cvarRiskFamily hβ Q)
    hQsym μ hS₀ w ⟨Real.sqrt ((1 - β) / β), ?_⟩
  rintro _ ⟨Q, ⟨hQS, hQm, hQc⟩, rfl⟩
  dsimp only
  have hQM2 : Q ∈ M2 n := hS.mem_M2 hQS
  have _ : IsProbabilityMeasure Q := hQM2.1
  rcases eq_or_lt_of_le (inner_posSemidef_nonneg_of_psd hS₀ w) with hzero | hpos
  · have hfn : (fun ξ : EuclideanSpace ℝ (Fin n) ↦
        -⟪w, ξ - μ⟫ / Real.sqrt ⟪w, S₀.toEuclideanLin w⟫) = fun _ ↦ 0 := by
      ext ξ; simp [← hzero]
    rw [hfn, (isPosHomogeneousRisk_cvarRiskFamily hβ Q).map_zero]
    exact Real.sqrt_nonneg _
  · set s := Real.sqrt ⟪w, S₀.toEuclideanLin w⟫
    have hs : 0 < s := Real.sqrt_pos.mpr hpos
    let f : EuclideanSpace ℝ (Fin n) → ℝ := fun ξ ↦ -⟪w, ξ - μ⟫ / s
    have hf_meas : Measurable f := (by fun_prop : Continuous f).measurable
    have hf_eq : f = fun ξ ↦ (-s⁻¹) * (⟪w, ξ⟫ - ⟪w, μ⟫) := by
      ext ξ; dsimp [f]; rw [inner_sub_right]; ring
    have hf_lp : MemLp f 2 Q := by
      rw [hf_eq]
      exact (((innerSL ℝ w).comp_memLp' hQM2.2).sub (memLp_const _)).const_mul (-s⁻¹)
    have hint_w : Integrable (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ⟪w, ξ⟫) Q :=
      ((innerSL ℝ w).comp_memLp' hQM2.2).integrable one_le_two
    have hf_int : ∫ ξ, f ξ ∂Q = 0 := by
      rw [hf_eq, integral_const_mul, integral_sub hint_w (integrable_const _),
        integral_const, smul_eq_mul, probReal_univ, one_mul,
        integral_inner_eq_of_mem_M2 hQM2 w, hQm, sub_self, mul_zero]
    have hf_sq : ∫ ξ, f ξ ^ 2 ∂Q = 1 := by
      have hsq_fn : (fun ξ ↦ f ξ ^ 2) = fun ξ ↦ s⁻¹ ^ 2 * ⟪w, ξ - μ⟫ ^ 2 := by
        ext ξ; dsimp [f]; ring
      rw [hsq_fn, integral_const_mul]
      have hcov_fn : (fun ξ : EuclideanSpace ℝ (Fin n) ↦ ⟪w, ξ - μ⟫ ^ 2) =
          fun ξ ↦ ⟪w, ξ - ∫ y, y ∂Q⟫ ^ 2 := by rw [hQm]
      rw [hcov_fn, integral_inner_sub_sq_eq_of_mem_M2 hQM2 w, hQc]
      have hsq : s ^ 2 = ⟪w, S₀.toEuclideanLin w⟫ := Real.sq_sqrt hpos.le
      rw [← hsq]; field_simp [hs.ne']
    have hν_prob : IsProbabilityMeasure (Q.map f) := isProb_map_meas_of_prob hf_meas
    have hν_lp : MemLp (id : ℝ → ℝ) 2 (Q.map f) :=
      (memLp_map_measure_iff aestronglyMeasurable_id hf_meas.aemeasurable).mpr hf_lp
    have hν_m : ∫ t, t ∂(Q.map f) = 0 := by
      change ∫ t, id t ∂(Q.map f) = 0
      rw [integral_map hf_meas.aemeasurable continuous_id.aestronglyMeasurable]
      exact hf_int
    have hν_sq : ∫ t, t ^ 2 ∂(Q.map f) = 1 := by
      rw [integral_map hf_meas.aemeasurable (by fun_prop)]
      exact hf_sq
    change cvarRiskFamily β Q f ≤ Real.sqrt ((1 - β) / β)
    rw [cvarRiskFamily_apply]
    exact cvar_upper_M2 hν_lp hν_m hν_sq hβ

/-- **Theorem 5 (`theorem:meanstd`) instantiated for `cvarRiskFamily β`** on `M2 n` (`β ∈ (0, 1)`,
`n ≥ 1`): explicit closed-form Gelbrich worst-case CVaR of a linear portfolio loss `-⟪w, ξ⟫`. -/
theorem worstCaseRisk_linear_gelbrich_cvar_M2 [NeZero n] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    (w : EuclideanSpace ℝ (Fin n)) :
    sSup ((fun Q ↦ cvarRiskFamily β Q (fun ξ ↦ -⟪w, ξ⟫)) ''
        gelbrichAmbiguitySet (M2 n) ρ μHat SHat) =
      -⟪μHat, w⟫ + Real.sqrt ((1 - β) / β) * Real.sqrt ⟪w, SHat.toEuclideanLin w⟫ +
        ρ * Real.sqrt (1 + (1 - β) / β) * ‖w‖ := by
  obtain ⟨_, hlp, hm, hs⟩ := twoPointStd_basic hβ
  have hwg := worstCaseRisk_linear_gelbrich (isStableAmbiguitySet_M2 n)
    ⟨embedE0 (twoPointStd β), embedE0_mem_M2 (n := n) hlp, embedE0_covMatrix_ne_zero hlp hm hs⟩
    (isLawInvariantFamily_cvarRiskFamily β (M2 n))
    (fun Q hQ ↦ have _ := hQ.1
      ⟨isTranslationInvariantRisk_cvarRiskFamily hβ Q, isPosHomogeneousRisk_cvarRiskFamily hβ Q⟩)
    (bddAbove_intrinsicStandardRiskSet_cvar Subset.rfl hβ)
    (by rw [intrinsicStandardRiskCoeff_cvar_M2 hβ]; positivity) hρ μHat hSHat w
  rw [intrinsicStandardRiskCoeff_cvar_M2 hβ,
    Real.sq_sqrt (div_nonneg (sub_pos.mpr hβ.2).le hβ.1.le)] at hwg
  exact hwg

/-- **Theorem 5 (`theorem:meanstd`) instantiated for `cvarRiskFamily β`** on
`{Q | IsSymmetricLinearUnimodal Q}` (`β ∈ (0, 1)`, `n ≥ 1`): explicit closed-form Gelbrich
worst-case CVaR of a linear portfolio loss `-⟪w, ξ⟫`. -/
theorem worstCaseRisk_linear_gelbrich_cvar_symmetricLinearUnimodal [NeZero n]
    {β : ℝ} (hβ : β ∈ Set.Ioo 0 1) {ρ : ℝ} (hρ : 0 ≤ ρ) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    (w : EuclideanSpace ℝ (Fin n)) :
    sSup ((fun Q ↦ cvarRiskFamily β Q (fun ξ ↦ -⟪w, ξ⟫)) ''
        gelbrichAmbiguitySet
          {Q : Measure (EuclideanSpace ℝ (Fin n)) | IsSymmetricLinearUnimodal Q} ρ μHat SHat) =
      -⟪μHat, w⟫ +
        (if β ≤ 1 / 3 then 2 / (3 * Real.sqrt β)
        else if β ≤ 2 / 3 then Real.sqrt 3 * (1 - β)
        else 2 * Real.sqrt (1 - β) / (3 * β)) * Real.sqrt ⟪w, SHat.toEuclideanLin w⟫ +
        ρ * Real.sqrt (1 + (if β ≤ 1 / 3 then 2 / (3 * Real.sqrt β)
          else if β ≤ 2 / 3 then Real.sqrt 3 * (1 - β)
          else 2 * Real.sqrt (1 - β) / (3 * β)) ^ 2) * ‖w‖ := by
  obtain ⟨_, hlp, hm, hs, hsym, hconv, hconc⟩ := symUnifMix_props one_pos le_rfl
  have hwg := worstCaseRisk_linear_gelbrich (isStableAmbiguitySet_symmetricLinearUnimodal n)
    ⟨embedE0 (symUnifMix 1), embedE0_mem_symmUnimodal (n := n) hlp hsym hconv hconc,
      embedE0_covMatrix_ne_zero hlp hm hs⟩
    (isLawInvariantFamily_cvarRiskFamily β (M2 n))
    (fun Q hQ ↦ have _ := hQ.mem_M2.1
      ⟨isTranslationInvariantRisk_cvarRiskFamily hβ Q, isPosHomogeneousRisk_cvarRiskFamily hβ Q⟩)
    (bddAbove_intrinsicStandardRiskSet_cvar
      (isStableAmbiguitySet_symmetricLinearUnimodal n).subset_M2 hβ)
    (by
      rw [intrinsicStandardRiskCoeff_cvar_symmetricLinearUnimodal hβ]
      have hβ0 : 0 < β := hβ.1
      have h1β : 0 ≤ 1 - β := sub_nonneg.mpr hβ.2.le
      split_ifs <;> positivity)
    hρ μHat hSHat w
  rwa [intrinsicStandardRiskCoeff_cvar_symmetricLinearUnimodal hβ] at hwg

/-- **Theorem 5 (`theorem:meanstd`), Wasserstein–Gaussian generated ambiguity set instantiation for
`cvarRiskFamily β`** (`β ∈ (0, 1)`, `n ≥ 1`): when `P_hat` is Gaussian with
`(TauCeti.covMatrix P_hat).PosDef`, the Wasserstein worst-case CVaR over
`wassersteinAmbiguitySet (generatedStructuralSet P_hat) ρ P_hat` coincides with the closed-form
Gelbrich risk formula. -/
theorem worstCaseRisk_linear_wasserstein_generated_cvar [NeZero n] {β : ℝ} (hβ : β ∈ Set.Ioo 0 1)
    {P_hat : Measure (EuclideanSpace ℝ (Fin n))} (hP : P_hat ∈ gaussianAmbiguitySet n)
    (hSHat : (TauCeti.covMatrix P_hat).PosDef) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (w : EuclideanSpace ℝ (Fin n)) :
    sSup ((fun Q ↦ cvarRiskFamily β Q (fun ξ ↦ -⟪w, ξ⟫)) ''
        wassersteinAmbiguitySet (generatedStructuralSet P_hat) ρ P_hat) =
      -⟪∫ x, x ∂P_hat, w⟫ +
        ((Real.sqrt (2 * Real.pi) * β)⁻¹ *
          Real.exp (-((gaussianReal 0 1).quantile (1 - β)) ^ 2 / 2)) *
          Real.sqrt ⟪w, (TauCeti.covMatrix P_hat).toEuclideanLin w⟫ +
        ρ * Real.sqrt (1 + ((Real.sqrt (2 * Real.pi) * β)⁻¹ *
          Real.exp (-((gaussianReal 0 1).quantile (1 - β)) ^ 2 / 2)) ^ 2) * ‖w‖ := by
  rw [generatedStructuralSet_eq_gaussianAmbiguitySet hP hSHat,
    ← generatedPreStructuralSet_eq_gaussianAmbiguitySet hP hSHat]
  have hww := worstCaseRisk_linear_wasserstein_generated hP hSHat
    (isLawInvariantFamily_cvarRiskFamily β (M2 n))
    (fun Q hQ ↦
      have _ := ((isStableAmbiguitySet_gaussianAmbiguitySet n).subset_M2 hQ).1
      ⟨isTranslationInvariantRisk_cvarRiskFamily hβ Q, isPosHomogeneousRisk_cvarRiskFamily hβ Q⟩)
    (bddAbove_intrinsicStandardRiskSet_cvar
      (isStableAmbiguitySet_gaussianAmbiguitySet n).subset_M2 hβ)
    (by
      rw [intrinsicStandardRiskCoeff_cvar_gaussian hβ]
      have hβ0 : 0 < β := hβ.1
      positivity)
    hρ w
  rwa [intrinsicStandardRiskCoeff_cvar_gaussian hβ] at hww

end Proposition8CVaR

/-! ### 4. Proposition 9 (`proposition:meanstd`): Mean–Standard Deviation Risk Coefficient -/

section Proposition9MeanStd

variable {n : ℕ}

/-- **Proposition 9 (`proposition:meanstd`) — Intrinsic formula**:
for any non-degenerate stable ambiguity set `S` and risk-aversion coefficient `β ∈ ℝ`,
`intrinsicStandardRiskCoeff S (meanStdRiskFamily β) = β`. -/
theorem intrinsicStandardRiskCoeff_meanStd [NeZero n]
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hS : IsStableAmbiguitySet S)
    (hQ₀ : ∃ Q₀ ∈ S, TauCeti.covMatrix Q₀ ≠ 0) (β : ℝ) :
    intrinsicStandardRiskCoeff S (meanStdRiskFamily β) = β := by
  obtain ⟨D₂, hD₂S, hD₂m, hD₂c⟩ :=
    nonempty_structuredChebyshevSet_of_stable hS hQ₀ 0 Matrix.PosSemidef.one
  have hD₂M2 : D₂ ∈ M2 n := hS.subset_M2 hD₂S
  have hv_m : ∫ x, ⟪unitBasisE0, x⟫ ∂D₂ = 0 := by
    rw [integral_inner_eq_of_mem_M2 hD₂M2 unitBasisE0, hD₂m, inner_zero_right]
  have hv_sq : ∫ x, ⟪unitBasisE0, x⟫ ^ 2 ∂D₂ = 1 := by
    rw [show (fun x : EuclideanSpace ℝ (Fin n) ↦ ⟪unitBasisE0, x⟫ ^ 2) =
        fun x ↦ ⟪unitBasisE0, x - ∫ y, y ∂D₂⟫ ^ 2 by rw [hD₂m]; ext x; simp,
      integral_inner_sub_sq_eq_of_mem_M2 hD₂M2 unitBasisE0, hD₂c, Matrix.toLpLin_one,
      LinearMap.id_apply, inner_unitBasisE0_self]
  have hconst {Q : Measure (EuclideanSpace ℝ (Fin n))} (hQ : Q ∈ S)
      {v : EuclideanSpace ℝ (Fin n)} (hm : ∫ x, ⟪v, x⟫ ∂Q = 0) (hs : ∫ x, ⟪v, x⟫ ^ 2 ∂Q = 1) :
      meanStdRiskFamily β Q (fun x ↦ ⟪v, x⟫) = β := by
    have _ : IsProbabilityMeasure Q := (hS.subset_M2 hQ).1
    rw [meanStdRiskFamily_apply, hm, zero_add,
      variance_of_integral_eq_zero (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
        ⟪v, x⟫).aemeasurable hm, hs, Real.sqrt_one, mul_one]
  have hset : intrinsicStandardRiskSet S (meanStdRiskFamily β) = {β} := by
    ext val; simp only [mem_intrinsicStandardRiskSet_iff, Set.mem_singleton_iff]
    exact ⟨fun ⟨Q, v, hQ, hm, hs, hval⟩ ↦ hval.trans (hconst hQ hm hs),
      fun h ↦ ⟨D₂, unitBasisE0, hD₂S, hv_m, hv_sq, h ▸ (hconst hD₂S hv_m hv_sq).symm⟩⟩
  rw [intrinsicStandardRiskCoeff_def, hset, csSup_singleton]

/-- **Proposition 9 (`proposition:meanstd`) — Parameter-dependent form**. -/
theorem standardRiskCoeff_meanStd
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hS : IsStableAmbiguitySet S)
    (hQ₀ : ∃ Q₀ ∈ S, TauCeti.covMatrix Q₀ ≠ 0) (β : ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) {S₀ : Matrix (Fin n) (Fin n) ℝ} (hS₀ : S₀.PosSemidef)
    {w : EuclideanSpace ℝ (Fin n)} (hw : 0 < ⟪w, S₀.toEuclideanLin w⟫) :
    standardRiskCoeff S (meanStdRiskFamily β) μ S₀ w = β := by
  have _ : NeZero n := neZero_of_inner_pos hw
  rw [standardRiskCoeff_eq_intrinsic hS hQ₀ (isLawInvariantFamily_meanStdRiskFamily β (M2 n))
      μ hS₀ hw,
    intrinsicStandardRiskCoeff_meanStd hS hQ₀ β]

/-- **Theorem 5 (`theorem:meanstd`) instantiated for `meanStdRiskFamily β`** on any non-degenerate
stable structural ambiguity set `S` (`β ≥ 0`): explicit closed-form Gelbrich worst-case
mean–standard deviation risk of a linear portfolio loss `-⟪w, ξ⟫`. -/
theorem worstCaseRisk_linear_gelbrich_meanStd
    {S : Set (Measure (EuclideanSpace ℝ (Fin n)))} (hS : IsStableAmbiguitySet S)
    (hQ₀ : ∃ Q₀ ∈ S, TauCeti.covMatrix Q₀ ≠ 0) (β : ℝ) (hβ : 0 ≤ β)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (μHat : EuclideanSpace ℝ (Fin n))
    {SHat : Matrix (Fin n) (Fin n) ℝ} (hSHat : SHat.PosSemidef)
    (w : EuclideanSpace ℝ (Fin n)) :
    sSup ((fun Q ↦ meanStdRiskFamily β Q (fun ξ ↦ -⟪w, ξ⟫)) ''
        gelbrichAmbiguitySet S ρ μHat SHat) =
      -⟪μHat, w⟫ + β * Real.sqrt ⟪w, SHat.toEuclideanLin w⟫ +
        ρ * Real.sqrt (1 + β ^ 2) * ‖w‖ := by
  have _ : NeZero n := ⟨fun hn ↦ by
    subst hn; obtain ⟨_, _, hne⟩ := hQ₀; exact hne (Subsingleton.elim _ _)⟩
  have hbdd : BddAbove (intrinsicStandardRiskSet S (meanStdRiskFamily β)) := by
    refine ⟨β, ?_⟩
    rintro _ ⟨Q, v, hQ, hm, hs, rfl⟩
    have _ : IsProbabilityMeasure Q := (hS.subset_M2 hQ).1
    rw [meanStdRiskFamily_apply, hm, zero_add,
      variance_of_integral_eq_zero (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin n) ↦
        ⟪v, x⟫).aemeasurable hm, hs, Real.sqrt_one, mul_one]
  have hwg := worstCaseRisk_linear_gelbrich hS hQ₀
    (isLawInvariantFamily_meanStdRiskFamily β (M2 n))
    (fun Q hQ ↦ have _ := (hS.subset_M2 hQ).1
      ⟨isTranslationInvariantRisk_meanStdRiskFamily β Q,
        isPosHomogeneousRisk_meanStdRiskFamily β Q⟩)
    hbdd (by rw [intrinsicStandardRiskCoeff_meanStd hS hQ₀ β]; exact hβ) hρ μHat hSHat w
  rwa [intrinsicStandardRiskCoeff_meanStd hS hQ₀ β] at hwg

example :
    let P₀ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 1
    let w : EuclideanSpace ℝ (Fin 2) := unitBasisE0
    let αu := if (1 / 2 : ℝ) ≤ 1 / 3 then 2 / (3 * Real.sqrt (1 / 2))
      else if (1 / 2 : ℝ) ≤ 2 / 3 then Real.sqrt 3 * (1 - (1 / 2 : ℝ))
      else 2 * Real.sqrt (1 - (1 / 2 : ℝ)) / (3 * (1 / 2 : ℝ))
    0 ≤ standardRiskCoeff (gaussianAmbiguitySet 2) (cvarRiskFamily (1 / 2)) 0 1 w ∧
      sSup ((fun Q ↦ cvarRiskFamily (1 / 2) Q (fun ξ ↦ -⟪w, ξ⟫)) ''
          gelbrichAmbiguitySet (M2 2) 1 0 1) =
        Real.sqrt ((1 - (1 / 2 : ℝ)) / (1 / 2)) *
            Real.sqrt ⟪w, (1 : Matrix _ _ ℝ).toEuclideanLin w⟫ +
          Real.sqrt (1 + (1 - (1 / 2 : ℝ)) / (1 / 2)) * ‖w‖ ∧
      sSup ((fun Q ↦ cvarRiskFamily (1 / 2) Q (fun ξ ↦ -⟪w, ξ⟫)) ''
          gelbrichAmbiguitySet
            {Q : Measure (EuclideanSpace ℝ (Fin 2)) | IsSymmetricLinearUnimodal Q} 1 0 1) =
        αu * Real.sqrt ⟪w, (1 : Matrix _ _ ℝ).toEuclideanLin w⟫ +
          Real.sqrt (1 + αu ^ 2) * ‖w‖ ∧
      sSup ((fun Q ↦ meanStdRiskFamily (1 / 2) Q (fun ξ ↦ -⟪w, ξ⟫)) ''
          gelbrichAmbiguitySet (gaussianAmbiguitySet 2) 1 0 1) =
        (1 / 2 : ℝ) * Real.sqrt ⟪w, (1 : Matrix _ _ ℝ).toEuclideanLin w⟫ +
          Real.sqrt (1 + (1 / 2 : ℝ) ^ 2) * ‖w‖ ∧
      sSup ((fun Q ↦ cvarRiskFamily (1 / 2) Q (fun ξ ↦ -⟪w, ξ⟫)) ''
          wassersteinAmbiguitySet (generatedStructuralSet P₀) 1 P₀) =
        ((Real.sqrt (2 * Real.pi) * (1 / 2))⁻¹ *
          Real.exp (-((gaussianReal 0 1).quantile (1 - (1 / 2 : ℝ))) ^ 2 / 2)) *
          Real.sqrt ⟪w, (TauCeti.covMatrix P₀).toEuclideanLin w⟫ +
          Real.sqrt (1 + ((Real.sqrt (2 * Real.pi) * (1 / 2))⁻¹ *
            Real.exp (-((gaussianReal 0 1).quantile (1 - (1 / 2 : ℝ))) ^ 2 / 2)) ^ 2) * ‖w‖ := by
  intro P₀ w αu
  have hβ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1 := ⟨by norm_num, by norm_num⟩
  have hmem : P₀ ∈ gaussianAmbiguitySet 2 := ⟨0, 1, Matrix.PosSemidef.one, rfl⟩
  have hM2 : P₀ ∈ M2 2 := (isStableAmbiguitySet_gaussianAmbiguitySet 2).subset_M2 hmem
  have hcov : TauCeti.covMatrix P₀ = 1 :=
    TauCeti.Probability.covMatrix_multivariateGaussian 0 Matrix.PosSemidef.one
  have hpd : (TauCeti.covMatrix P₀).PosDef := by rw [hcov]; exact Matrix.PosDef.one
  have hsym : IsSymmetricDist P₀ := by
    refine ⟨hM2, 0, ?_⟩
    simp only [sub_zero, zero_sub, Measure.map_id']
    have hneg : (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x) =
        fun x ↦ (-1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin x + 0 := by ext x i; simp
    rw [hneg, TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one (-1) 0]
    dsimp [P₀]; congr 1 <;> simp
  refine ⟨standardRiskCoeff_nonneg_cvar_of_structural
      (isStableAmbiguitySet_gaussianAmbiguitySet 2).isStructuralAmbiguitySet hβ
      ⟨P₀, hmem, hsym, hpd⟩ 0 Matrix.PosSemidef.one w, ?_, ?_, ?_, ?_⟩
  · simpa using worstCaseRisk_linear_gelbrich_cvar_M2 hβ zero_le_one 0 Matrix.PosSemidef.one w
  · simpa [αu] using worstCaseRisk_linear_gelbrich_cvar_symmetricLinearUnimodal hβ zero_le_one 0
      Matrix.PosSemidef.one w
  · simpa using worstCaseRisk_linear_gelbrich_meanStd (isStableAmbiguitySet_gaussianAmbiguitySet 2)
      ⟨P₀, hmem, by rw [hcov]; exact one_ne_zero⟩ (1 / 2) (by norm_num) zero_le_one 0
      Matrix.PosSemidef.one w
  · simpa [P₀, integral_id_multivariateGaussian] using
      worstCaseRisk_linear_wasserstein_generated_cvar hβ hmem hpd zero_le_one w

end Proposition9MeanStd

end Papers.arxiv_2112_09959

end
