module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed El Maazouz, Ahmed Sani, "New
   copulas and their applications to symmetrizations of bivariate copulas", arXiv:2106.14240v1,
   https://arxiv.org/abs/2106.14240v1. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_14240.Defs

import PaperLib.Probability.Copula.Shuffle
import Mathlib.Analysis.Convex.Combination
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Concordance Measures and Tail Dependence under Symmetrization

This module formalizes Proposition 2.9(2)–(5) and its convex-envelope corollary from Section 2
of El Maazouz and Sani (`arXiv:2106.14240v1`):
- bilinearity of the concordance functional `concordanceQ` under convex mixtures `Copula.mix` and
  invariance of `concordanceQ · Π`, `concordanceQ · M`, and `concordanceQ · W` under transpose
  `C.swap` and survival `C.survival`,
- invariance of Spearman's `ρ`, Gini's `γ`, and Blomqvist's `β` under symmetrization `symmetrize C`
  (`C_S`) and radial symmetrization `radialSymmetrize C` (`C_R`) (Proposition 2.9(2)–(3)),
- strict non-invariance of Kendall's `τ` under both `symmetrize` and `radialSymmetrize`, witnessed
  explicitly by a two-piece shuffle of Min,
- invariance of lower and upper tail-dependence parameters under `symmetrize` and averaging of
  lower and upper tail-dependence parameters to `(λ_L + λ_U) / 2` under `radialSymmetrize`
  (Proposition 2.9(4)–(5)), and
- invariance of Spearman's `ρ`, Gini's `γ`, and Blomqvist's `β` across the convex hull of
  `{C, C_S, C_R}`.

## Main declarations

* `Papers.arxiv_2106_14240.concordanceQ_mix_left`,
  `Papers.arxiv_2106_14240.concordanceQ_mix_right`: bilinearity of `concordanceQ` under convex
  mixtures of bivariate copulas.
* `Papers.arxiv_2106_14240.concordanceQ_swap_indep`,
  `Papers.arxiv_2106_14240.concordanceQ_swap_frechetUpper`,
  `Papers.arxiv_2106_14240.concordanceQ_swap_frechetLower`,
  `Papers.arxiv_2106_14240.concordanceQ_survival_indep`,
  `Papers.arxiv_2106_14240.concordanceQ_survival_frechetUpper`,
  `Papers.arxiv_2106_14240.concordanceQ_survival_frechetLower`: symmetry of `concordanceQ` with
  respect to `Π`, `M`, and `W`.
* `Papers.arxiv_2106_14240.spearmanRhoCopula_symmetrize`,
  `Papers.arxiv_2106_14240.giniGamma_symmetrize`,
  `Papers.arxiv_2106_14240.blomqvistBetaCopula_symmetrize`,
  `Papers.arxiv_2106_14240.exists_kendallTauCopula_symmetrize_ne`: Proposition 2.9(2).
* `Papers.arxiv_2106_14240.spearmanRhoCopula_radialSymmetrize`,
  `Papers.arxiv_2106_14240.giniGamma_radialSymmetrize`,
  `Papers.arxiv_2106_14240.blomqvistBetaCopula_radialSymmetrize`,
  `Papers.arxiv_2106_14240.exists_kendallTauCopula_radialSymmetrize_ne`: Proposition 2.9(3).
* `Papers.arxiv_2106_14240.hasLowerTailDep_symmetrize_iff`,
  `Papers.arxiv_2106_14240.hasUpperTailDep_symmetrize_iff`,
  `Papers.arxiv_2106_14240.hasLowerTailDep_radialSymmetrize`,
  `Papers.arxiv_2106_14240.hasUpperTailDep_radialSymmetrize`: Proposition 2.9(4)–(5).
* `Papers.arxiv_2106_14240.spearmanRhoCopula_of_mem_convexHull`,
  `Papers.arxiv_2106_14240.giniGamma_of_mem_convexHull`,
  `Papers.arxiv_2106_14240.blomqvistBetaCopula_of_mem_convexHull`: invariance on the convex
  envelope of `{C, C_S, C_R}`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2106.14240v1`):
* Proposition 2.9(2) (`main.tex:334`, `364-391`): `spearmanRhoCopula_symmetrize`,
  `giniGamma_symmetrize`, `blomqvistBetaCopula_symmetrize`,
  `exists_kendallTauCopula_symmetrize_ne`.
* Proposition 2.9(3) (`main.tex:335`, `392`): `spearmanRhoCopula_radialSymmetrize`,
  `giniGamma_radialSymmetrize`, `blomqvistBetaCopula_radialSymmetrize`,
  `exists_kendallTauCopula_radialSymmetrize_ne`.
* Proposition 2.9(4) (`main.tex:336-337`, `393`): `hasLowerTailDep_symmetrize_iff`,
  `hasUpperTailDep_symmetrize_iff`.
* Proposition 2.9(5) (`main.tex:338-339`, `394`): `hasLowerTailDep_radialSymmetrize`,
  `hasUpperTailDep_radialSymmetrize`.
* Convex-envelope corollary (`main.tex:399`): `spearmanRhoCopula_of_mem_convexHull`,
  `giniGamma_of_mem_convexHull`, `blomqvistBetaCopula_of_mem_convexHull`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2106_14240

private lemma coe_halfUnit : (halfUnit : ℝ) = 1 / 2 := rfl

/-! ### Bilinearity and Symmetry of the Concordance Functional -/

private lemma integrable_cdf_measure (C₁ C₂ : Copula) :
    Integrable (fun z : ℝ × ℝ ↦ C₁.cdf z.1 z.2) C₂.measure := by
  refine Integrable.of_bound C₁.continuous_uncurry_cdf.measurable.aestronglyMeasurable 1 ?_
  refine Filter.Eventually.of_forall fun z ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by rw [C₁.cdf_def]; exact C₁.nonneg _ _), C₁.cdf_def]
  exact C₁.le_one _ _

private lemma cdf_mix (t : unitInterval) (C₁ C₂ : Copula) (x y : ℝ) :
    (Copula.mix t C₁ C₂).cdf x y = (1 - (t : ℝ)) * C₁.cdf x y + (t : ℝ) * C₂.cdf x y := by
  simp only [Copula.cdf_def, Copula.mix_apply]

private lemma measure_mix (t : unitInterval) (D₁ D₂ : Copula) :
    (Copula.mix t D₁ D₂).measure =
      ENNReal.ofReal (1 - (t : ℝ)) • D₁.measure + ENNReal.ofReal (t : ℝ) • D₂.measure := by
  have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  have h2 : 0 ≤ (t : ℝ) := t.2.1
  let μ : Measure (ℝ × ℝ) :=
    ENNReal.ofReal (1 - (t : ℝ)) • D₁.measure + ENNReal.ofReal (t : ℝ) • D₂.measure
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, measure_univ,
      smul_eq_mul, mul_one, ← ENNReal.ofReal_add h1 h2, sub_add_cancel, ENNReal.ofReal_one]⟩
  refine ((Copula.eq_measure_iff_jointCdf (π := μ) (C := Copula.mix t D₁ D₂)).mpr fun x y ↦ ?_).symm
  have hreal : μ.real (Set.Iic x ×ˢ Set.Iic y) =
      (1 - (t : ℝ)) * D₁.measure.real (Set.Iic x ×ˢ Set.Iic y) +
        (t : ℝ) * D₂.measure.real (Set.Iic x ×ˢ Set.Iic y) := by
    simp only [μ, Measure.real, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
      ENNReal.toReal_mul, ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2]
  rw [jointCdf_def, hreal, ← jointCdf_def, ← jointCdf_def, D₁.jointCdf_measure,
    D₂.jointCdf_measure, cdf_mix]

/-- Left linearity of `concordanceQ` with respect to convex mixtures `Copula.mix`. -/
theorem concordanceQ_mix_left (t : unitInterval) (C₁ C₂ D : Copula) :
    concordanceQ (Copula.mix t C₁ C₂) D =
      (1 - (t : ℝ)) * concordanceQ C₁ D + (t : ℝ) * concordanceQ C₂ D := by
  simp only [concordanceQ_def, cdf_mix]
  rw [integral_add ((integrable_cdf_measure C₁ D).const_mul _)
    ((integrable_cdf_measure C₂ D).const_mul _), integral_const_mul, integral_const_mul]
  ring

/-- Right linearity of `concordanceQ` with respect to convex mixtures `Copula.mix`. -/
theorem concordanceQ_mix_right (t : unitInterval) (C D₁ D₂ : Copula) :
    concordanceQ C (Copula.mix t D₁ D₂) =
      (1 - (t : ℝ)) * concordanceQ C D₁ + (t : ℝ) * concordanceQ C D₂ := by
  have h1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
  have h2 : 0 ≤ (t : ℝ) := t.2.1
  simp only [concordanceQ_def, measure_mix]
  rw [integral_add_measure
    ((integrable_cdf_measure C D₁).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_cdf_measure C D₂).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2]
  ring

private lemma measure_swap (C : Copula) :
    C.swap.measure = C.measure.map Prod.swap := by
  have hprob : IsProbabilityMeasure (C.measure.map Prod.swap) :=
    ⟨by rw [Measure.map_apply measurable_swap MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine ((Copula.eq_measure_iff_jointCdf (π := C.measure.map Prod.swap) (C := C.swap)).mpr
    fun x y ↦ ?_).symm
  rw [jointCdf_def,
    map_measureReal_apply measurable_swap (measurableSet_Iic.prod measurableSet_Iic)]
  have hpre : Prod.swap ⁻¹' (Set.Iic x ×ˢ Set.Iic y) = Set.Iic y ×ˢ Set.Iic x := by ext z; simp
  rw [hpre, ← jointCdf_def, C.jointCdf_measure, Copula.cdf_def, Copula.cdf_def, Copula.swap_apply]

/-- Simultaneous transpose invariance `𝒬(C₁^T, C₂^T) = 𝒬(C₁, C₂)`. -/
theorem concordanceQ_swap_swap (C₁ C₂ : Copula) :
    concordanceQ C₁.swap C₂.swap = concordanceQ C₁ C₂ := by
  have hm : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ C₁.swap.cdf z.1 z.2) (C₂.measure.map Prod.swap) :=
    C₁.swap.continuous_uncurry_cdf.measurable.aestronglyMeasurable
  simp only [concordanceQ_def, measure_swap]
  rw [integral_map measurable_swap.aemeasurable hm]
  congr 2
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  simp [Copula.cdf_def, Copula.swap_apply]

/-- Integral representation `𝒬(C, M) = 4 ∫_0^1 C(t, t) dt - 1` along the main diagonal. -/
theorem concordanceQ_frechetUpper_eq (C : Copula) :
    concordanceQ C Copula.frechetUpper = 4 * (∫ t in (0 : ℝ)..1, C.cdf t t) - 1 := by
  have hm : Measurable (fun u : ℝ ↦ (u, u)) := measurable_id.prodMk measurable_id
  have hf : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ C.cdf z.1 z.2)
      (unitUniformMeasure.map (fun u : ℝ ↦ (u, u))) :=
    C.continuous_uncurry_cdf.measurable.aestronglyMeasurable
  simp only [concordanceQ_def, Copula.measure_frechetUpper]
  rw [integral_map hm.aemeasurable hf, integral_unitUniformMeasure]

/-- Integral representation `𝒬(C, W) = 4 ∫_0^1 C(t, 1 - t) dt - 1` along the anti-diagonal. -/
theorem concordanceQ_frechetLower_eq (C : Copula) :
    concordanceQ C Copula.frechetLower = 4 * (∫ t in (0 : ℝ)..1, C.cdf t (1 - t)) - 1 := by
  have hm : Measurable (fun u : ℝ ↦ (u, 1 - u)) :=
    measurable_id.prodMk (measurable_const.sub measurable_id)
  have hf : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ C.cdf z.1 z.2)
      (unitUniformMeasure.map (fun u : ℝ ↦ (u, 1 - u))) :=
    C.continuous_uncurry_cdf.measurable.aestronglyMeasurable
  simp only [concordanceQ_def, Copula.measure_frechetLower]
  rw [integral_map hm.aemeasurable hf, integral_unitUniformMeasure]

/-- Transpose invariance `𝒬(C^T, Π) = 𝒬(C, Π)`. -/
theorem concordanceQ_swap_indep (C : Copula) :
    concordanceQ C.swap Copula.indep = concordanceQ C Copula.indep := by
  have h1 := spearmanRhoCopula_eq_spearmanRho C.swap
  have h2 := spearmanRhoCopula_eq_spearmanRho C
  rw [spearmanRhoCopula_def] at h1 h2
  rw [C.spearmanRho_swap] at h1
  linarith

/-- Transpose invariance `𝒬(C^T, M) = 𝒬(C, M)`. -/
theorem concordanceQ_swap_frechetUpper (C : Copula) :
    concordanceQ C.swap Copula.frechetUpper = concordanceQ C Copula.frechetUpper := by
  rw [concordanceQ_frechetUpper_eq, concordanceQ_frechetUpper_eq]
  congr 2
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [Copula.cdf_def, Copula.swap_apply]

/-- Transpose invariance `𝒬(C^T, W) = 𝒬(C, W)`. -/
theorem concordanceQ_swap_frechetLower (C : Copula) :
    concordanceQ C.swap Copula.frechetLower = concordanceQ C Copula.frechetLower := by
  rw [concordanceQ_frechetLower_eq, concordanceQ_frechetLower_eq]
  congr 2
  have hcomp : (∫ t in (0 : ℝ)..1, C.cdf (1 - t) (1 - (1 - t))) =
      ∫ t in (0 : ℝ)..1, C.cdf t (1 - t) := by
    have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := (1 : ℝ))
      (fun t ↦ C.cdf t (1 - t)) (1 : ℝ)
    rw [sub_self, sub_zero] at h; exact h
  calc (∫ t in (0 : ℝ)..1, C.swap.cdf t (1 - t))
      = ∫ t in (0 : ℝ)..1, C.cdf (1 - t) (1 - (1 - t)) := by
          refine intervalIntegral.integral_congr fun t _ ↦ ?_
          simp only [Copula.cdf_def, Copula.swap_apply, sub_sub_cancel]
    _ = ∫ t in (0 : ℝ)..1, C.cdf t (1 - t) := hcomp

/-- Survival invariance `𝒬(Ĉ, Π) = 𝒬(C, Π)`. -/
theorem concordanceQ_survival_indep (C : Copula) :
    concordanceQ C.survival Copula.indep = concordanceQ C Copula.indep := by
  have h1 := spearmanRhoCopula_eq_spearmanRho C.survival
  have h2 := spearmanRhoCopula_eq_spearmanRho C
  rw [spearmanRhoCopula_def] at h1 h2
  rw [C.spearmanRho_survival] at h1
  linarith

/-- Survival invariance `𝒬(Ĉ, M) = 𝒬(C, M)`. -/
theorem concordanceQ_survival_frechetUpper (C : Copula) :
    concordanceQ C.survival Copula.frechetUpper = concordanceQ C Copula.frechetUpper := by
  rw [concordanceQ_frechetUpper_eq, concordanceQ_frechetUpper_eq]
  congr 2
  have hcomp : (∫ t in (0 : ℝ)..1, C.cdf (1 - t) (1 - t)) = ∫ t in (0 : ℝ)..1, C.cdf t t := by
    have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := (1 : ℝ))
      (fun t ↦ C.cdf t t) (1 : ℝ)
    rw [sub_self, sub_zero] at h; exact h
  have hcont : Continuous (fun t : ℝ ↦ C.cdf (1 - t) (1 - t)) :=
    C.continuous_uncurry_cdf.comp ((continuous_const.sub continuous_id).prodMk
      (continuous_const.sub continuous_id))
  calc (∫ t in (0 : ℝ)..1, C.survival.cdf t t)
      = ∫ t in (0 : ℝ)..1, (t + t - 1 + C.cdf (1 - t) (1 - t)) := by
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [Set.uIcc_of_le zero_le_one] at ht
          have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
          rw [C.survival.cdf_of_mem_Icc ht ht, C.survival_apply, C.cdf_of_mem_Icc ht' ht']; rfl
    _ = (∫ t in (0 : ℝ)..1, (t + t - 1)) + ∫ t in (0 : ℝ)..1, C.cdf (1 - t) (1 - t) :=
          intervalIntegral.integral_add
            (((continuous_id.add continuous_id).sub continuous_const).intervalIntegrable 0 1)
            (hcont.intervalIntegrable 0 1)
    _ = ((∫ t in (0 : ℝ)..1, (t + t)) - ∫ _ in (0 : ℝ)..1, (1 : ℝ)) +
          ∫ t in (0 : ℝ)..1, C.cdf t t := by
          have hi1 : IntervalIntegrable (fun t : ℝ ↦ t + t) volume 0 1 :=
            (continuous_id.add continuous_id).intervalIntegrable 0 1
          have hi2 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 1 :=
            continuous_const.intervalIntegrable 0 1
          rw [intervalIntegral.integral_sub hi1 hi2, hcomp]
    _ = (((∫ t in (0 : ℝ)..1, t) + ∫ t in (0 : ℝ)..1, t) - 1) +
          ∫ t in (0 : ℝ)..1, C.cdf t t := by
          have hi3 : IntervalIntegrable (fun t : ℝ ↦ t) volume 0 1 :=
            continuous_id.intervalIntegrable 0 1
          rw [intervalIntegral.integral_add hi3 hi3]
          simp
    _ = ∫ t in (0 : ℝ)..1, C.cdf t t := by simp; ring

/-- Survival invariance `𝒬(Ĉ, W) = 𝒬(C, W)`. -/
theorem concordanceQ_survival_frechetLower (C : Copula) :
    concordanceQ C.survival Copula.frechetLower = concordanceQ C Copula.frechetLower := by
  rw [concordanceQ_frechetLower_eq, concordanceQ_frechetLower_eq]
  congr 2
  have hcomp : (∫ t in (0 : ℝ)..1, C.cdf (1 - t) (1 - (1 - t))) =
      ∫ t in (0 : ℝ)..1, C.cdf t (1 - t) := by
    have h := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := (1 : ℝ))
      (fun t ↦ C.cdf t (1 - t)) (1 : ℝ)
    rw [sub_self, sub_zero] at h; exact h
  calc (∫ t in (0 : ℝ)..1, C.survival.cdf t (1 - t))
      = ∫ t in (0 : ℝ)..1, C.cdf (1 - t) (1 - (1 - t)) := by
          refine intervalIntegral.integral_congr fun t ht ↦ ?_
          rw [Set.uIcc_of_le zero_le_one] at ht
          have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
          have ht'' : 1 - (1 - t) ∈ Set.Icc (0 : ℝ) 1 :=
            ⟨sub_nonneg.mpr ht'.2, sub_le_self _ ht'.1⟩
          have hs1 : unitInterval.symm ⟨t, ht⟩ = ⟨1 - t, ht'⟩ := Subtype.ext rfl
          have hs2 : unitInterval.symm ⟨1 - t, ht'⟩ = ⟨1 - (1 - t), ht''⟩ := Subtype.ext rfl
          rw [C.survival.cdf_of_mem_Icc ht ht', C.survival_apply, hs1, hs2,
            C.cdf_of_mem_Icc ht' ht'']
          dsimp only; ring
    _ = ∫ t in (0 : ℝ)..1, C.cdf t (1 - t) := hcomp

/-! ### Proposition 2.9(2)–(3): Concordance Measures under `C_S` and `C_R` -/

/-- **Proposition 2.9(2) (Spearman's `ρ`)**: `ρ(C_S) = ρ(C)`. -/
theorem spearmanRhoCopula_symmetrize (C : Copula) :
    spearmanRhoCopula (symmetrize C) = spearmanRhoCopula C := by
  rw [spearmanRhoCopula_def, spearmanRhoCopula_def, symmetrize_def, concordanceQ_mix_left,
    concordanceQ_swap_indep, coe_halfUnit]
  ring

/-- **Proposition 2.9(2) (Gini's `γ`)**: `γ(C_S) = γ(C)`. -/
theorem giniGamma_symmetrize (C : Copula) :
    giniGamma (symmetrize C) = giniGamma C := by
  rw [giniGamma_def, giniGamma_def, symmetrize_def, concordanceQ_mix_left, concordanceQ_mix_left,
    concordanceQ_swap_frechetUpper, concordanceQ_swap_frechetLower, coe_halfUnit]
  ring

/-- **Proposition 2.9(2) (Blomqvist's `β`)**: `β(C_S) = β(C)`. -/
theorem blomqvistBetaCopula_symmetrize (C : Copula) :
    blomqvistBetaCopula (symmetrize C) = blomqvistBetaCopula C := by
  rw [blomqvistBetaCopula_def, blomqvistBetaCopula_def, symmetrize_def, Copula.blomqvistBeta_mix,
    Copula.blomqvistBeta_swap, coe_halfUnit]
  ring

/-- **Proposition 2.9(3) (Spearman's `ρ`)**: `ρ(C_R) = ρ(C)`. -/
theorem spearmanRhoCopula_radialSymmetrize (C : Copula) :
    spearmanRhoCopula (radialSymmetrize C) = spearmanRhoCopula C := by
  rw [spearmanRhoCopula_def, spearmanRhoCopula_def, radialSymmetrize_def, concordanceQ_mix_left,
    concordanceQ_survival_indep, coe_halfUnit]
  ring

/-- **Proposition 2.9(3) (Gini's `γ`)**: `γ(C_R) = γ(C)`. -/
theorem giniGamma_radialSymmetrize (C : Copula) :
    giniGamma (radialSymmetrize C) = giniGamma C := by
  rw [giniGamma_def, giniGamma_def, radialSymmetrize_def, concordanceQ_mix_left,
    concordanceQ_mix_left, concordanceQ_survival_frechetUpper, concordanceQ_survival_frechetLower,
    coe_halfUnit]
  ring

/-- **Proposition 2.9(3) (Blomqvist's `β`)**: `β(C_R) = β(C)`. -/
theorem blomqvistBetaCopula_radialSymmetrize (C : Copula) :
    blomqvistBetaCopula (radialSymmetrize C) = blomqvistBetaCopula C := by
  rw [blomqvistBetaCopula_def, blomqvistBetaCopula_def, radialSymmetrize_def,
    Copula.blomqvistBeta_mix, Copula.blomqvistBeta_survival, coe_halfUnit]
  ring

/-! ### Non-invariance of Kendall's `τ` under `C_S` and `C_R` -/

private noncomputable def twoPieceShuffle (a : unitInterval) : Copula :=
  Copula.shuffleM (UnitPartition.two a) Fin.revPerm (fun _ ↦ 1)

private noncomputable def twoPieceShift (a : ℝ) (u : ℝ) : ℝ × ℝ :=
  (u, if u ≤ a then u + (1 - a) else u - a)

private lemma twoPieceShuffle_apply (a u v : unitInterval) :
    twoPieceShuffle a u v =
      max 0 (min (u : ℝ) (min (a : ℝ) ((v : ℝ) + (a : ℝ) - 1))) +
        max 0 (min ((u : ℝ) - (a : ℝ)) (v : ℝ)) := by
  rw [twoPieceShuffle, Copula.shuffleM_apply, Fin.sum_univ_two,
    shuffleBlock_of_eq_one _ _ rfl, shuffleBlock_of_eq_one _ _ rfl]
  have hrev0 : (Fin.revPerm (0 : Fin 2)) = 1 := rfl
  have hrev1 : (Fin.revPerm (1 : Fin 2)) = 0 := rfl
  have hp0 : ((UnitPartition.two a).pts (Fin.castSucc 0) : ℝ) = 0 := by simp
  have hp1 : ((UnitPartition.two a).pts (Fin.castSucc 1) : ℝ) = a :=
    congrArg Subtype.val (UnitPartition.pts_two_one a)
  have hl0 : (UnitPartition.two a).pieceLen 0 = (a : ℝ) := UnitPartition.pieceLen_two_zero a
  have hl1 : (UnitPartition.two a).pieceLen 1 = 1 - (a : ℝ) := UnitPartition.pieceLen_two_one a
  have hrp0 : (((UnitPartition.two a).reindex Fin.revPerm).pts (Fin.castSucc 0) : ℝ) = 0 := by simp
  have hrp1 :
      (((UnitPartition.two a).reindex Fin.revPerm).pts (Fin.castSucc 1) : ℝ) = 1 - (a : ℝ) := by
    rw [UnitPartition.reindex_revPerm, UnitPartition.pts_rev]; simp
  simp only [hrev0, hrev1, hp0, hp1, hl0, hl1, hrp0, hrp1, sub_zero]
  have hu0 : 0 ≤ (u : ℝ) := u.2.1
  have hu1 : (u : ℝ) ≤ 1 := u.2.2
  have hv0 : 0 ≤ (v : ℝ) := v.2.1
  have ha0 : 0 ≤ (a : ℝ) := a.2.1
  have ha1 : (a : ℝ) ≤ 1 := a.2.2
  congr 1
  · have hmina : min (min (u : ℝ) (a : ℝ)) (min (max ((v : ℝ) - (1 - (a : ℝ))) 0) (a : ℝ)) =
        min (min (u : ℝ) (a : ℝ)) (max ((v : ℝ) + (a : ℝ) - 1) 0) := by
      have : (v : ℝ) - (1 - (a : ℝ)) = (v : ℝ) + (a : ℝ) - 1 := by ring
      rw [this]
      exact le_antisymm
        (le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)))
        (le_min (min_le_left _ _)
          (le_min (min_le_right _ _) ((min_le_left _ _).trans (min_le_right _ _))))
    rw [max_eq_left hu0, hmina]
    by_cases hva : (v : ℝ) + (a : ℝ) - 1 ≤ 0
    · rw [max_eq_right hva, min_eq_right (le_min hu0 ha0),
        max_eq_left (min_le_of_right_le (min_le_of_right_le hva))]
    · push Not at hva
      rw [max_eq_left hva.le, min_assoc, max_eq_right (le_min hu0 (le_min ha0 hva.le))]
  · have hle1a : max ((u : ℝ) - (a : ℝ)) 0 ≤ 1 - (a : ℝ) := max_le (by linarith) (by linarith)
    rw [max_eq_left hv0, ← min_assoc, min_eq_left hle1a]
    by_cases hua : (u : ℝ) - (a : ℝ) ≤ 0
    · rw [max_eq_right hua, min_eq_left hv0, min_eq_left (by linarith),
        max_eq_left (min_le_of_left_le hua)]
    · push Not at hua
      rw [max_eq_left hua.le, min_eq_left (min_le_of_left_le (by linarith)),
        max_eq_right (le_min hua.le hv0)]

private lemma swap_twoPieceShuffle (a : unitInterval) :
    (twoPieceShuffle a).swap = twoPieceShuffle (unitInterval.symm a) := by
  rw [twoPieceShuffle, twoPieceShuffle, Copula.swap_shuffleM, UnitPartition.reindex_revPerm,
    UnitPartition.rev_two]
  have hperm : (Fin.revPerm : Equiv.Perm (Fin 2)).symm = Fin.revPerm := by
    ext i; fin_cases i <;> rfl
  rw [hperm]; rfl

private lemma survival_twoPieceShuffle (a : unitInterval) :
    (twoPieceShuffle a).survival = twoPieceShuffle (unitInterval.symm a) := by
  rw [twoPieceShuffle, twoPieceShuffle, Copula.survival_shuffleM, UnitPartition.rev_two]
  have hperm : Fin.revPerm.trans ((Fin.revPerm : Equiv.Perm (Fin 2)).trans Fin.revPerm) =
      Fin.revPerm := by
    ext i; fin_cases i <;> rfl
  rw [hperm]; rfl

private lemma measureReal_Ioc_unitUniform (p q : ℝ) :
    unitUniformMeasure.real (Set.Ioc p q) = max 0 (min q 1) - max 0 (min (min p q) 1) := by
  by_cases hpq : p ≤ q
  · have h := congrArg unitUniformMeasure.real (Set.Iic_union_Ioc_eq_Iic hpq).symm
    rw [measureReal_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc,
      measureReal_Iic_unitUniformMeasure, measureReal_Iic_unitUniformMeasure] at h
    rw [min_eq_left hpq]
    linarith
  · push Not at hpq
    rw [Set.Ioc_eq_empty (not_lt.mpr hpq.le), measureReal_empty, min_eq_right hpq.le, sub_self]

private lemma measure_twoPieceShuffle (a : unitInterval) :
    (twoPieceShuffle a).measure = unitUniformMeasure.map (twoPieceShift (a : ℝ)) := by
  have hm : Measurable (twoPieceShift (a : ℝ)) :=
    measurable_id.prodMk (Measurable.ite measurableSet_Iic
      (measurable_id.add measurable_const) (measurable_id.sub measurable_const))
  have hprob : IsProbabilityMeasure (unitUniformMeasure.map (twoPieceShift (a : ℝ))) :=
    ⟨by rw [Measure.map_apply hm MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine ((Copula.eq_measure_iff_jointCdf
    (π := unitUniformMeasure.map (twoPieceShift (a : ℝ))) (C := twoPieceShuffle a)).mpr
    fun x y ↦ ?_).symm
  rw [jointCdf_def, map_measureReal_apply hm (measurableSet_Iic.prod measurableSet_Iic)]
  have hsplit : twoPieceShift (a : ℝ) ⁻¹' (Set.Iic x ×ˢ Set.Iic y) =
      Set.Iic (min (min (a : ℝ) x) (y + (a : ℝ) - 1)) ∪
        Set.Ioc (a : ℝ) (min x (y + (a : ℝ))) := by
    ext u
    simp only [twoPieceShift, mem_preimage, mem_prod, mem_Iic, mem_union, mem_Ioc, le_min_iff]
    split_ifs with hua
    · refine ⟨fun ⟨hux, huy⟩ ↦ Or.inl ⟨⟨hua, hux⟩, by linarith⟩, ?_⟩
      rintro (⟨⟨_, hux⟩, huy⟩ | ⟨hau, _⟩)
      · exact ⟨hux, by linarith⟩
      · exact absurd hua (not_le.mpr hau)
    · push Not at hua
      refine ⟨fun ⟨hux, huy⟩ ↦ Or.inr ⟨hua, hux, by linarith⟩, ?_⟩
      rintro (⟨⟨hua', _⟩, _⟩ | ⟨_, hux, huy⟩)
      · exact absurd hua' (not_le.mpr hua)
      · exact ⟨hux, by linarith⟩
  have hdisj : Disjoint (Set.Iic (min (min (a : ℝ) x) (y + (a : ℝ) - 1)))
      (Set.Ioc (a : ℝ) (min x (y + (a : ℝ)))) :=
    Set.disjoint_left.mpr fun _ hu1 hu2 ↦
      not_lt_of_ge (le_min_iff.mp (le_min_iff.mp (Set.mem_Iic.mp hu1)).1).1 hu2.1
  rw [hsplit, measureReal_union hdisj measurableSet_Ioc, measureReal_Iic_unitUniformMeasure,
    measureReal_Ioc_unitUniform]
  have ha0 : 0 ≤ (a : ℝ) := a.2.1
  have ha1 : (a : ℝ) ≤ 1 := a.2.2
  by_cases hx0 : x < 0
  · rw [(twoPieceShuffle a).cdf_of_nonpos_left hx0.le y,
      max_eq_left (min_le_of_left_le (min_le_of_left_le (min_le_of_right_le hx0.le))),
      max_eq_left (min_le_of_left_le (min_le_of_left_le hx0.le)),
      max_eq_left (min_le_of_left_le (min_le_of_right_le (min_le_of_left_le hx0.le)))]; ring
  by_cases hy0 : y < 0
  · rw [(twoPieceShuffle a).cdf_of_nonpos_right x hy0.le,
      max_eq_left (min_le_of_left_le (min_le_of_right_le (by linarith))),
      min_eq_right ((min_le_right _ _).trans (by linarith))]; ring
  push Not at hx0 hy0
  by_cases hx1 : 1 ≤ x
  · rw [(twoPieceShuffle a).cdf_of_one_le_left hx1 y,
      min_eq_left (ha1.trans hx1), min_eq_left ((min_le_left _ _).trans ha1),
      show min (a : ℝ) (min x (y + (a : ℝ))) = min (a : ℝ) (y + (a : ℝ)) by
        rw [← min_assoc, min_eq_left (ha1.trans hx1)],
      min_eq_left ((min_le_left _ _).trans ha1)]
    by_cases hy1 : 1 ≤ y
    · have hm1 : min (a : ℝ) (y + (a : ℝ) - 1) = (a : ℝ) := min_eq_left (by linarith)
      have hm2 : min (min x (y + (a : ℝ))) 1 = 1 := min_eq_right (le_min hx1 (by linarith))
      have hm3 : min (a : ℝ) (y + (a : ℝ)) = (a : ℝ) := min_eq_left (by linarith)
      rw [Set.projIcc_of_right_le zero_le_one hy1, hm1, hm2, hm3, max_eq_right ha0,
        max_eq_right zero_le_one]
      change (a : ℝ) + (1 - (a : ℝ)) = 1; ring
    · push Not at hy1
      have hm1 : min (a : ℝ) (y + (a : ℝ) - 1) = y + (a : ℝ) - 1 := min_eq_right (by linarith)
      have hm3 : min (a : ℝ) (y + (a : ℝ)) = (a : ℝ) := min_eq_left (by linarith)
      rw [Set.projIcc_of_mem zero_le_one (show y ∈ Set.Icc (0 : ℝ) 1 from ⟨hy0, hy1.le⟩),
        hm1, hm3, max_eq_right ha0]
      by_cases hya : y + (a : ℝ) ≤ 1
      · rw [min_eq_right (hya.trans hx1), min_eq_left hya, max_eq_left (by linarith),
          max_eq_right (by linarith)]
        change 0 + (y + (a : ℝ) - (a : ℝ)) = y; ring
      · push Not at hya
        rw [min_eq_right (le_min hx1 hya.le), max_eq_right (by linarith),
          max_eq_right zero_le_one]
        change (y + (a : ℝ) - 1) + (1 - (a : ℝ)) = y; ring
  by_cases hy1 : 1 ≤ y
  · push Not at hx1
    rw [(twoPieceShuffle a).cdf_of_one_le_right x hy1,
      Set.projIcc_of_mem zero_le_one (show x ∈ Set.Icc (0 : ℝ) 1 from ⟨hx0, hx1.le⟩),
      show min (min (a : ℝ) x) (y + (a : ℝ) - 1) = min (a : ℝ) x from
        min_eq_left (min_le_of_left_le (by linarith)),
      min_eq_left ((min_le_left _ _).trans ha1), min_eq_left (show x ≤ y + (a : ℝ) by linarith),
      min_eq_left hx1.le, min_eq_left ((min_le_left _ _).trans ha1),
      max_eq_right (le_min ha0 hx0), max_eq_right hx0]; ring
  push Not at hx1 hy1
  rw [(twoPieceShuffle a).cdf_of_mem_Icc ⟨hx0, hx1.le⟩ ⟨hy0, hy1.le⟩, twoPieceShuffle_apply,
    show min (min (min (a : ℝ) x) (y + (a : ℝ) - 1)) 1 = min x (min (a : ℝ) (y + (a : ℝ) - 1)) by
      have : min (min (a : ℝ) x) (y + (a : ℝ) - 1) = min x (min (a : ℝ) (y + (a : ℝ) - 1)) := by
        ac_rfl
      rw [this]; exact min_eq_left ((min_le_left _ _).trans hx1.le),
    min_eq_left ((min_le_left _ _).trans hx1.le), min_eq_left ((min_le_left _ _).trans ha1)]
  congr 1
  by_cases hxa : x ≤ (a : ℝ)
  · have hxa' : x - (a : ℝ) ≤ 0 := by linarith
    rw [min_eq_right ((min_le_left _ _).trans hxa),
      max_eq_right (le_min hx0 (by linarith)), sub_self]
    exact (max_eq_left (min_le_of_left_le hxa')).symm
  · push Not at hxa
    have hm' : min (a : ℝ) (min x (y + (a : ℝ))) = (a : ℝ) := by
      rw [← min_assoc, min_eq_left hxa.le, min_eq_left (by linarith)]
    rw [hm', max_eq_right ha0, max_eq_right (le_min hx0 (by linarith))]
    by_cases hxy : x ≤ y + (a : ℝ)
    · rw [min_eq_left hxy, min_eq_left (by linarith), max_eq_right (by linarith)]
    · push Not at hxy
      rw [min_eq_right hxy.le, min_eq_right (by linarith), max_eq_right hy0]; ring

private noncomputable def thirdUnit : unitInterval := ⟨1 / 3, by norm_num, by norm_num⟩

private lemma intervalIntegrable_cdf_twoPieceShift (C : Copula) (a u v : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ C.cdf (twoPieceShift a t).1 (twoPieceShift a t).2)
      volume u v := by
  have hm : Measurable (fun t : ℝ ↦ C.cdf (twoPieceShift a t).1 (twoPieceShift a t).2) :=
    C.continuous_uncurry_cdf.measurable.comp (measurable_id.prodMk (Measurable.ite
      measurableSet_Iic (measurable_id.add measurable_const) (measurable_id.sub measurable_const)))
  have hfin : IsFiniteMeasure (volume.restrict (Set.uIcc u v)) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have hint : IntegrableOn (fun t : ℝ ↦ C.cdf (twoPieceShift a t).1 (twoPieceShift a t).2)
      (Set.uIcc u v) volume := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by rw [C.cdf_def]; exact C.nonneg _ _), C.cdf_def]
    exact C.le_one _ _
  exact hint.intervalIntegrable

private lemma twoPieceShuffle_third_mem {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (twoPieceShuffle thirdUnit).cdf x y =
      max 0 (min x (min (1 / 3 : ℝ) (y - 2 / 3))) + max 0 (min (x - 1 / 3) y) := by
  rw [(twoPieceShuffle thirdUnit).cdf_of_mem_Icc hx hy, twoPieceShuffle_apply]
  have ha : (thirdUnit : ℝ) = 1 / 3 := rfl
  have hy' : y + (1 / 3 : ℝ) - 1 = y - 2 / 3 := by ring
  rw [ha, hy']

private lemma kendallTauCopula_twoPieceShuffle_third :
    kendallTauCopula (twoPieceShuffle thirdUnit) = 1 / 9 := by
  let C := twoPieceShuffle thirdUnit
  have hm : Measurable (twoPieceShift (1 / 3 : ℝ)) :=
    measurable_id.prodMk (Measurable.ite measurableSet_Iic
      (measurable_id.add measurable_const) (measurable_id.sub measurable_const))
  have hf : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ C.cdf p.1 p.2)
      (unitUniformMeasure.map (twoPieceShift (1 / 3 : ℝ))) :=
    C.continuous_uncurry_cdf.measurable.aestronglyMeasurable
  rw [kendallTauCopula_def, concordanceQ_def, measure_twoPieceShuffle]
  change 4 * (∫ z : ℝ × ℝ, (fun p : ℝ × ℝ ↦ C.cdf p.1 p.2) z
      ∂unitUniformMeasure.map (twoPieceShift (1 / 3 : ℝ))) - 1 = 1 / 9
  rw [integral_map hm.aemeasurable hf, integral_unitUniformMeasure,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_cdf_twoPieceShift C (1 / 3) 0 (1 / 3))
      (intervalIntegrable_cdf_twoPieceShift C (1 / 3) (1 / 3) 1)]
  have h1 : (∫ t in (0 : ℝ)..(1 / 3 : ℝ), C.cdf (twoPieceShift (1 / 3 : ℝ) t).1
      (twoPieceShift (1 / 3 : ℝ) t).2) = 1 / 18 := by
    have hcongr : (∫ t in (0 : ℝ)..(1 / 3 : ℝ), C.cdf (twoPieceShift (1 / 3 : ℝ) t).1
        (twoPieceShift (1 / 3 : ℝ) t).2) = ∫ t in (0 : ℝ)..(1 / 3 : ℝ), t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at ht
      have h0 : 0 ≤ t := ht.1; have h3 : t ≤ 1 / 3 := ht.2
      simp only [twoPieceShift, ite_eq_left_iff.mpr (fun hnot ↦ absurd h3 hnot)]
      have hy : t + (1 - 1 / 3 : ℝ) - 2 / 3 = t := by ring
      rw [twoPieceShuffle_third_mem ⟨h0, by linarith⟩ ⟨by linarith, by linarith⟩,
        min_eq_right (show (1 / 3 : ℝ) ≥ t + (1 - 1 / 3) - 2 / 3 by linarith), hy,
        min_self, max_eq_right h0, max_eq_left (min_le_of_left_le (by linarith))]; ring
    rw [hcongr, integral_id]; norm_num
  have h2 : (∫ t in (1 / 3 : ℝ)..1, C.cdf (twoPieceShift (1 / 3 : ℝ) t).1
      (twoPieceShift (1 / 3 : ℝ) t).2) = 2 / 9 := by
    have hcongr : (∫ t in (1 / 3 : ℝ)..1, C.cdf (twoPieceShift (1 / 3 : ℝ) t).1
        (twoPieceShift (1 / 3 : ℝ) t).2) = ∫ t in (1 / 3 : ℝ)..1, (t - 1 / 3) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
      rw [Set.uIoc_of_le (by norm_num)] at ht
      have h3 : (1 / 3 : ℝ) < t := ht.1; have h1' : t ≤ 1 := ht.2
      simp only [twoPieceShift, ite_eq_right_iff.mpr (fun hle ↦ absurd h3 (not_lt.mpr hle))]
      rw [twoPieceShuffle_third_mem ⟨by linarith, h1'⟩ ⟨by linarith, by linarith⟩,
        min_eq_right (show (1 / 3 : ℝ) ≥ t - 1 / 3 - 2 / 3 by linarith),
        min_eq_right (show t ≥ t - 1 / 3 - 2 / 3 by linarith),
        min_self, max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    rw [hcongr, intervalIntegral.integral_sub (f := fun t : ℝ ↦ t) (g := fun _ : ℝ ↦ (1 / 3 : ℝ))
      (continuous_id.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
      integral_id, intervalIntegral.integral_const]; norm_num
  rw [h1, h2]; norm_num

private lemma concordanceQ_swap_twoPieceShuffle_third :
    concordanceQ (twoPieceShuffle thirdUnit).swap (twoPieceShuffle thirdUnit) = -1 / 3 := by
  let C := twoPieceShuffle thirdUnit
  have hm : Measurable (twoPieceShift (1 / 3 : ℝ)) :=
    measurable_id.prodMk (Measurable.ite measurableSet_Iic
      (measurable_id.add measurable_const) (measurable_id.sub measurable_const))
  have hf : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ C.swap.cdf p.1 p.2)
      (unitUniformMeasure.map (twoPieceShift (1 / 3 : ℝ))) :=
    C.swap.continuous_uncurry_cdf.measurable.aestronglyMeasurable
  rw [concordanceQ_def, measure_twoPieceShuffle]
  change 4 * (∫ z : ℝ × ℝ, (fun p : ℝ × ℝ ↦ C.swap.cdf p.1 p.2) z
      ∂unitUniformMeasure.map (twoPieceShift (1 / 3 : ℝ))) - 1 = -1 / 3
  rw [integral_map hm.aemeasurable hf, integral_unitUniformMeasure,
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_cdf_twoPieceShift C.swap (1 / 3) 0 (1 / 3))
      (intervalIntegrable_cdf_twoPieceShift C.swap (1 / 3) (1 / 3) 1),
    ← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_cdf_twoPieceShift C.swap (1 / 3) (1 / 3) (2 / 3))
      (intervalIntegrable_cdf_twoPieceShift C.swap (1 / 3) (2 / 3) 1)]
  have h1 : (∫ t in (0 : ℝ)..(1 / 3 : ℝ), C.swap.cdf (twoPieceShift (1 / 3 : ℝ) t).1
      (twoPieceShift (1 / 3 : ℝ) t).2) = 1 / 18 := by
    have hcongr : (∫ t in (0 : ℝ)..(1 / 3 : ℝ), C.swap.cdf (twoPieceShift (1 / 3 : ℝ) t).1
        (twoPieceShift (1 / 3 : ℝ) t).2) = ∫ t in (0 : ℝ)..(1 / 3 : ℝ), t := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by norm_num)] at ht
      have h0 : 0 ≤ t := ht.1; have h3 : t ≤ 1 / 3 := ht.2
      simp only [twoPieceShift, ite_eq_left_iff.mpr (fun hnot ↦ absurd h3 hnot)]
      rw [C.swap.cdf_of_mem_Icc ⟨h0, by linarith⟩ ⟨by linarith, by linarith⟩, C.swap_apply,
        ← C.cdf_of_mem_Icc ⟨by linarith, by linarith⟩ ⟨h0, by linarith⟩,
        twoPieceShuffle_third_mem ⟨by linarith, by linarith⟩ ⟨h0, by linarith⟩,
        min_eq_right (show (1 / 3 : ℝ) ≥ t - 2 / 3 by linarith),
        min_eq_right (show t + (1 - 1 / 3) ≥ t - 2 / 3 by linarith),
        min_eq_right (show t + (1 - 1 / 3) - 1 / 3 ≥ t by linarith),
        max_eq_left (by linarith), max_eq_right h0]; ring
    rw [hcongr, integral_id]; norm_num
  have h2 : (∫ t in (1 / 3 : ℝ)..(2 / 3 : ℝ), C.swap.cdf (twoPieceShift (1 / 3 : ℝ) t).1
      (twoPieceShift (1 / 3 : ℝ) t).2) = 0 := by
    have hcongr : (∫ t in (1 / 3 : ℝ)..(2 / 3 : ℝ), C.swap.cdf (twoPieceShift (1 / 3 : ℝ) t).1
        (twoPieceShift (1 / 3 : ℝ) t).2) = ∫ _ in (1 / 3 : ℝ)..(2 / 3 : ℝ), (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
      rw [Set.uIoc_of_le (by norm_num)] at ht
      have h3 : (1 / 3 : ℝ) < t := ht.1; have h6 : t ≤ 2 / 3 := ht.2
      simp only [twoPieceShift, ite_eq_right_iff.mpr (fun hle ↦ absurd h3 (not_lt.mpr hle))]
      rw [C.swap.cdf_of_mem_Icc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩, C.swap_apply,
        ← C.cdf_of_mem_Icc ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩,
        twoPieceShuffle_third_mem ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩,
        min_eq_right (show (1 / 3 : ℝ) ≥ t - 2 / 3 by linarith),
        min_eq_right (show t - 1 / 3 ≥ t - 2 / 3 by linarith),
        min_eq_left (show t - 1 / 3 - 1 / 3 ≤ t by linarith),
        max_eq_left (by linarith), max_eq_left (by linarith)]; ring
    rw [hcongr, intervalIntegral.integral_zero]
  have h3 : (∫ t in (2 / 3 : ℝ)..1, C.swap.cdf (twoPieceShift (1 / 3 : ℝ) t).1
      (twoPieceShift (1 / 3 : ℝ) t).2) = 1 / 9 := by
    have hcongr : (∫ t in (2 / 3 : ℝ)..1, C.swap.cdf (twoPieceShift (1 / 3 : ℝ) t).1
        (twoPieceShift (1 / 3 : ℝ) t).2) = ∫ t in (2 / 3 : ℝ)..1, (2 * t - 4 / 3) := by
      refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht ↦ ?_)
      rw [Set.uIoc_of_le (by norm_num)] at ht
      have h6 : (2 / 3 : ℝ) < t := ht.1; have h1' : t ≤ 1 := ht.2
      simp only [twoPieceShift,
        ite_eq_right_iff.mpr (fun hle ↦ absurd (show (1 / 3 : ℝ) < t by linarith) (not_lt.mpr hle))]
      rw [C.swap.cdf_of_mem_Icc ⟨by linarith, h1'⟩ ⟨by linarith, by linarith⟩, C.swap_apply,
        ← C.cdf_of_mem_Icc ⟨by linarith, by linarith⟩ ⟨by linarith, h1'⟩,
        twoPieceShuffle_third_mem ⟨by linarith, by linarith⟩ ⟨by linarith, h1'⟩,
        min_eq_right (show (1 / 3 : ℝ) ≥ t - 2 / 3 by linarith),
        min_eq_right (show t - 1 / 3 ≥ t - 2 / 3 by linarith),
        min_eq_left (show t - 1 / 3 - 1 / 3 ≤ t by linarith),
        max_eq_right (by linarith), max_eq_right (by linarith)]; ring
    rw [hcongr,
      intervalIntegral.integral_sub (f := fun t : ℝ ↦ 2 * t) (g := fun _ : ℝ ↦ (4 / 3 : ℝ))
        ((continuous_const.mul continuous_id).intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, integral_id,
      intervalIntegral.integral_const]; norm_num
  rw [h1, h2, h3]; norm_num

private lemma kendallTauCopula_symmetrize_twoPieceShuffle_third :
    kendallTauCopula (symmetrize (twoPieceShuffle thirdUnit)) = -1 / 9 := by
  let C := twoPieceShuffle thirdUnit
  have h1 : concordanceQ C C = 1 / 9 := kendallTauCopula_twoPieceShuffle_third
  have h2 : concordanceQ C.swap C = -1 / 3 := concordanceQ_swap_twoPieceShuffle_third
  have h3 : concordanceQ C C.swap = -1 / 3 := by rw [← concordanceQ_swap_swap, C.swap_swap, h2]
  have h4 : concordanceQ C.swap C.swap = 1 / 9 := by rw [concordanceQ_swap_swap, h1]
  change concordanceQ (Copula.mix halfUnit C C.swap) (Copula.mix halfUnit C C.swap) = -1 / 9
  rw [concordanceQ_mix_left, concordanceQ_mix_right, concordanceQ_mix_right, h1, h2, h3, h4,
    coe_halfUnit]
  norm_num

/-- **Proposition 2.9(2) (non-invariance of Kendall's `τ`)**: symmetrization `C ↦ C_S` does not
preserve Kendall's `τ` in general. -/
theorem exists_kendallTauCopula_symmetrize_ne :
    ∃ C : Copula, kendallTauCopula (symmetrize C) ≠ kendallTauCopula C := by
  refine ⟨twoPieceShuffle thirdUnit, ?_⟩
  rw [kendallTauCopula_symmetrize_twoPieceShuffle_third, kendallTauCopula_twoPieceShuffle_third]
  norm_num

/-- **Proposition 2.9(3) (non-invariance of Kendall's `τ`)**: radial symmetrization `C ↦ C_R`
does not preserve Kendall's `τ` in general. -/
theorem exists_kendallTauCopula_radialSymmetrize_ne :
    ∃ C : Copula, kendallTauCopula (radialSymmetrize C) ≠ kendallTauCopula C := by
  refine ⟨twoPieceShuffle thirdUnit, ?_⟩
  have hrad : radialSymmetrize (twoPieceShuffle thirdUnit) =
      symmetrize (twoPieceShuffle thirdUnit) := by
    rw [radialSymmetrize_def, symmetrize_def, survival_twoPieceShuffle, swap_twoPieceShuffle]
  rw [hrad, kendallTauCopula_symmetrize_twoPieceShuffle_third,
    kendallTauCopula_twoPieceShuffle_third]
  norm_num

/-! ### Proposition 2.9(4)–(5): Tail Dependence under `C_S` and `C_R` -/

private lemma lowerTailQuotient_symmetrize (C : Copula) (u : ℝ) :
    (symmetrize C).lowerTailQuotient u = C.lowerTailQuotient u := by
  have hcdf : (symmetrize C).cdf u u = C.cdf u u := by
    simp only [Copula.cdf_def, symmetrize_apply]; ring
  rw [Copula.lowerTailQuotient_def, Copula.lowerTailQuotient_def, hcdf]

private lemma upperTailQuotient_symmetrize (C : Copula) (u : ℝ) :
    (symmetrize C).upperTailQuotient u = C.upperTailQuotient u := by
  have hcdf : (symmetrize C).cdf u u = C.cdf u u := by
    simp only [Copula.cdf_def, symmetrize_apply]; ring
  rw [Copula.upperTailQuotient_def, Copula.upperTailQuotient_def, hcdf]

/-- **Proposition 2.9(4) (lower tail dependence)**: `C_S` has lower tail-dependence parameter `c`
if and only if `C` does. -/
theorem hasLowerTailDep_symmetrize_iff {C : Copula} {c : ℝ} :
    (symmetrize C).HasLowerTailDep c ↔ C.HasLowerTailDep c := by
  rw [Copula.hasLowerTailDep_iff, Copula.hasLowerTailDep_iff,
    funext (lowerTailQuotient_symmetrize C)]

/-- **Proposition 2.9(4) (upper tail dependence)**: `C_S` has upper tail-dependence parameter `c`
if and only if `C` does. -/
theorem hasUpperTailDep_symmetrize_iff {C : Copula} {c : ℝ} :
    (symmetrize C).HasUpperTailDep c ↔ C.HasUpperTailDep c := by
  rw [Copula.hasUpperTailDep_iff, Copula.hasUpperTailDep_iff,
    funext (upperTailQuotient_symmetrize C)]

/-- **Proposition 2.9(5) (lower tail dependence of `C_R`)**: if `C` has lower and upper
tail-dependence parameters `lL` and `lU`, then `C_R` has lower tail-dependence parameter
`(lL + lU) / 2`. -/
theorem hasLowerTailDep_radialSymmetrize {C : Copula} {lL lU : ℝ}
    (hL : C.HasLowerTailDep lL) (hU : C.HasUpperTailDep lU) :
    (radialSymmetrize C).HasLowerTailDep ((lL + lU) / 2) := by
  have hmix := hL.mix halfUnit (Copula.hasUpperTailDep_iff_survival.mp hU)
  have hval : (1 - (halfUnit : ℝ)) * lL + (halfUnit : ℝ) * lU = (lL + lU) / 2 := by
    rw [coe_halfUnit]; ring
  rwa [← radialSymmetrize_def, hval] at hmix

/-- **Proposition 2.9(5) (upper tail dependence of `C_R`)**: if `C` has lower and upper
tail-dependence parameters `lL` and `lU`, then `C_R` has upper tail-dependence parameter
`(lL + lU) / 2`. -/
theorem hasUpperTailDep_radialSymmetrize {C : Copula} {lL lU : ℝ}
    (hL : C.HasLowerTailDep lL) (hU : C.HasUpperTailDep lU) :
    (radialSymmetrize C).HasUpperTailDep ((lL + lU) / 2) := by
  have hsurvL : C.survival.HasUpperTailDep lL := by
    rw [Copula.hasUpperTailDep_iff_survival, C.survival_survival]; exact hL
  have hmix := hU.mix halfUnit hsurvL
  have hval : (1 - (halfUnit : ℝ)) * lU + (halfUnit : ℝ) * lL = (lL + lU) / 2 := by
    rw [coe_halfUnit]; ring
  rwa [← radialSymmetrize_def, hval] at hmix

/-! ### Convex-Envelope Invariance of `ρ`, `γ`, and `β` -/

private lemma exists_weights_of_mem_convexHull {C D : Copula}
    (hD : D.toContinuousMap ∈ convexHull ℝ
      ({C.toContinuousMap, (symmetrize C).toContinuousMap,
        (radialSymmetrize C).toContinuousMap} : Set (C(unitInterval × unitInterval, ℝ)))) :
    ∃ a b c : ℝ, a + b + c = 1 ∧
      ∀ u v : unitInterval,
        D u v = a * C u v + b * symmetrize C u v + c * radialSymmetrize C u v := by
  rw [mem_convexHull_iff_exists_fintype] at hD
  rcases hD with ⟨ι, _, w, z, _, hwsum, hzmem, hzw⟩
  have hpoint : ∀ i : ι, ∃ α β γ : ℝ, α + β + γ = 1 ∧
      z i = α • C.toContinuousMap + β • (symmetrize C).toContinuousMap +
        γ • (radialSymmetrize C).toContinuousMap := by
    intro i
    rcases hzmem i with h1 | h2 | h3
    · exact ⟨1, 0, 0, by norm_num, by simp [h1]⟩
    · exact ⟨0, 1, 0, by norm_num, by simp [h2]⟩
    · rw [Set.mem_singleton_iff] at h3; exact ⟨0, 0, 1, by norm_num, by simp [h3]⟩
  choose α β γ hsum hrep using hpoint
  refine ⟨∑ i, w i * α i, ∑ i, w i * β i, ∑ i, w i * γ i, ?_, fun u v ↦ ?_⟩
  · calc (∑ i, w i * α i) + (∑ i, w i * β i) + (∑ i, w i * γ i)
        = ∑ i, w i * (α i + β i + γ i) := by simp only [← Finset.sum_add_distrib, mul_add]
      _ = 1 := by simp only [hsum, mul_one, hwsum]
  · have hfun := DFunLike.congr_fun hzw.symm (u, v)
    simp only [Copula.toContinuousMap_apply, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul] at hfun
    rw [hfun]
    have hterm : ∀ i : ι, w i * z i (u, v) =
        (w i * α i) * C u v + (w i * β i) * symmetrize C u v +
          (w i * γ i) * radialSymmetrize C u v := by
      intro i
      have hi := DFunLike.congr_fun (hrep i) (u, v)
      simp only [ContinuousMap.coe_add, ContinuousMap.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Copula.toContinuousMap_apply] at hi
      rw [hi]; ring
    simp only [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]

private lemma concordanceQ_of_affineComb {C D E : Copula} {a b c : ℝ} (habc : a + b + c = 1)
    (hD : ∀ u v : unitInterval,
      D u v = a * C u v + b * symmetrize C u v + c * radialSymmetrize C u v) :
    concordanceQ D E =
      a * concordanceQ C E + b * concordanceQ (symmetrize C) E +
        c * concordanceQ (radialSymmetrize C) E := by
  have hcdf : ∀ z : ℝ × ℝ,
      D.cdf z.1 z.2 = (a * C.cdf z.1 z.2 + b * (symmetrize C).cdf z.1 z.2) +
        c * (radialSymmetrize C).cdf z.1 z.2 := fun z ↦ by simp only [Copula.cdf_def, hD]
  simp only [concordanceQ_def, hcdf]
  rw [integral_add
    (f := fun z : ℝ × ℝ ↦ a * C.cdf z.1 z.2 + b * (symmetrize C).cdf z.1 z.2)
    (g := fun z : ℝ × ℝ ↦ c * (radialSymmetrize C).cdf z.1 z.2)
    (((integrable_cdf_measure C E).const_mul a).add
      ((integrable_cdf_measure (symmetrize C) E).const_mul b))
    ((integrable_cdf_measure (radialSymmetrize C) E).const_mul c),
    integral_add (f := fun z : ℝ × ℝ ↦ a * C.cdf z.1 z.2)
      (g := fun z : ℝ × ℝ ↦ b * (symmetrize C).cdf z.1 z.2)
      ((integrable_cdf_measure C E).const_mul a)
      ((integrable_cdf_measure (symmetrize C) E).const_mul b),
    integral_const_mul, integral_const_mul, integral_const_mul]
  linear_combination habc

/-- **Convex-envelope invariance (Spearman's `ρ`)**: every copula `D` in the convex hull of
`{C, C_S, C_R}` satisfies `ρ(D) = ρ(C)`. -/
theorem spearmanRhoCopula_of_mem_convexHull {C D : Copula}
    (hD : D.toContinuousMap ∈ convexHull ℝ
      ({C.toContinuousMap, (symmetrize C).toContinuousMap,
        (radialSymmetrize C).toContinuousMap} : Set (C(unitInterval × unitInterval, ℝ)))) :
    spearmanRhoCopula D = spearmanRhoCopula C := by
  rcases exists_weights_of_mem_convexHull hD with ⟨a, b, c, habc, hpt⟩
  have h1 := spearmanRhoCopula_symmetrize C
  have h2 := spearmanRhoCopula_radialSymmetrize C
  simp only [spearmanRhoCopula_def] at h1 h2 ⊢
  rw [concordanceQ_of_affineComb habc hpt]
  linear_combination (3 * concordanceQ C Copula.indep) * habc + b * h1 + c * h2

/-- **Convex-envelope invariance (Gini's `γ`)**: every copula `D` in the convex hull of
`{C, C_S, C_R}` satisfies `γ(D) = γ(C)`. -/
theorem giniGamma_of_mem_convexHull {C D : Copula}
    (hD : D.toContinuousMap ∈ convexHull ℝ
      ({C.toContinuousMap, (symmetrize C).toContinuousMap,
        (radialSymmetrize C).toContinuousMap} : Set (C(unitInterval × unitInterval, ℝ)))) :
    giniGamma D = giniGamma C := by
  rcases exists_weights_of_mem_convexHull hD with ⟨a, b, c, habc, hpt⟩
  have h1 := giniGamma_symmetrize C
  have h2 := giniGamma_radialSymmetrize C
  simp only [giniGamma_def] at h1 h2 ⊢
  rw [concordanceQ_of_affineComb habc hpt, concordanceQ_of_affineComb habc hpt]
  linear_combination (concordanceQ C Copula.frechetUpper + concordanceQ C Copula.frechetLower) *
    habc + b * h1 + c * h2

/-- **Convex-envelope invariance (Blomqvist's `β`)**: every copula `D` in the convex hull of
`{C, C_S, C_R}` satisfies `β(D) = β(C)`. -/
theorem blomqvistBetaCopula_of_mem_convexHull {C D : Copula}
    (hD : D.toContinuousMap ∈ convexHull ℝ
      ({C.toContinuousMap, (symmetrize C).toContinuousMap,
        (radialSymmetrize C).toContinuousMap} : Set (C(unitInterval × unitInterval, ℝ)))) :
    blomqvistBetaCopula D = blomqvistBetaCopula C := by
  rcases exists_weights_of_mem_convexHull hD with ⟨a, b, c, habc, hpt⟩
  have h1 := blomqvistBetaCopula_symmetrize C
  have h2 := blomqvistBetaCopula_radialSymmetrize C
  simp only [blomqvistBetaCopula_eq] at h1 h2 ⊢
  rw [hpt halfUnit halfUnit]
  linear_combination (4 * (C halfUnit halfUnit : ℝ) - 1) * habc + b * h1 + c * h2 + habc

end Papers.arxiv_2106_14240
