module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed El Maazouz, Ahmed Sani, "New
   copulas and their applications to symmetrizations of bivariate copulas", arXiv:2106.14240,
   https://arxiv.org/abs/2106.14240. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Dependence.Copula.Basic
public import PaperLib.Statistics.Dependence.Copula.Sklar
public import PaperLib.Statistics.Dependence.Concordance.Kendall
public import PaperLib.Statistics.Dependence.Concordance.Spearman
public import PaperLib.Probability.Copula.Symmetry
public import PaperLib.Probability.Copula.Asymmetry
public import PaperLib.Probability.Copula.Measure
public import PaperLib.Probability.Copula.DiagonalTail

import PaperLib.Statistics.Dependence.Concordance.ArchimedeanKendall
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.MeasureTheory.Measure.Real

/-!
# Core Definitions for Symmetrizations and Perturbations of Bivariate Copulas

This module defines the paper-specific objects from Section 1 and Section 2 of El Maazouz and
Sani (`arXiv:2106.14240`) on top of `ProbabilityTheory.Copula`:
- the sets `symmetricSet` (`𝒮`) and `radiallySymmetricSet` (`ℛ`) of symmetric and radially
  symmetric bivariate copulas,
- the symmetrized copula `symmetrize C` (`C_S = (C + C^T) / 2`) and radial symmetrized copula
  `radialSymmetrize C` (`C_R = (C + Ĉ) / 2`),
- the uniform-norm asymmetry measures `asymmetryMeasure C` (`μ(C) = ‖(C - C^T) / 2‖`) and
  `radialAsymmetryMeasure C` (`ν(C) = ‖(C - Ĉ) / 2‖`),
- the concordance functional `concordanceQ C₁ C₂` (`𝒬(C₁, C₂)`), Kendall's `τ`, Spearman's `ρ`,
  Gini's `γ`, and Blomqvist's `β`,
- the tail-dependence limit bridge (`Theorem 1.3`), and
- the Marshall–Olkin copula family `marshallOlkinCopula α β`.

## Main declarations

* `Papers.arxiv_2106_14240.symmetricSet`, `Papers.arxiv_2106_14240.radiallySymmetricSet`:
  sets of symmetric and radially symmetric bivariate copulas.
* `Papers.arxiv_2106_14240.symmetrize`, `Papers.arxiv_2106_14240.radialSymmetrize`:
  symmetrized and radially symmetrized copulas `C_S` and `C_R`.
* `Papers.arxiv_2106_14240.asymmetryMeasure`, `Papers.arxiv_2106_14240.radialAsymmetryMeasure`:
  uniform-norm asymmetry and radial asymmetry measures `μ(C)` and `ν(C)`.
* `Papers.arxiv_2106_14240.concordanceQ`, `Papers.arxiv_2106_14240.kendallTauCopula`,
  `Papers.arxiv_2106_14240.spearmanRhoCopula`, `Papers.arxiv_2106_14240.giniGamma`,
  `Papers.arxiv_2106_14240.blomqvistBetaCopula`: concordance functional and measures.
* `Papers.arxiv_2106_14240.upperTailQuotient_eq_two_sub`,
  `Papers.arxiv_2106_14240.sklarCopula_upper_tail_prob`,
  `Papers.arxiv_2106_14240.sklarCopula_lower_tail_prob`: tail dependence limit formulas.
* `Papers.arxiv_2106_14240.marshallOlkinCopula`: two-parameter Marshall–Olkin copula family.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2106.14240`):
* `\label{def1}`: `ProbabilityTheory.Copula` (imported from `PaperLib`).
* Section 1 survival copula definition (`main.tex:193-200`): `ProbabilityTheory.Copula.survival`.
* Section 1 concordance definitions (`main.tex:211-222`): `concordanceQ`, `kendallTauCopula`,
  `spearmanRhoCopula`, `giniGamma`, `blomqvistBetaCopula`.
* Section 1 tail dependence theorem (`main.tex:242-249`): `upperTailQuotient_eq_two_sub`,
  `hasUpperTailDep_iff_two_sub`, `sklarCopula_upper_tail_prob`, `sklarCopula_lower_tail_prob`.
* Section 2 definitions (`main.tex:258-268`, `297-304`, `316-321`): `symmetricSet`,
  `radiallySymmetricSet`, `symmetrize`, `radialSymmetrize`, `asymmetryMeasure`,
  `radialAsymmetryMeasure`.
* Section 2 Example 2.2(2) (`main.tex:272`): `marshallOlkinCopula`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology

namespace Papers.arxiv_2106_14240

/-- The midpoint `1 / 2` in `unitInterval`. -/
@[expose] def halfUnit : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- The set `𝒮` of symmetric (exchangeable) bivariate copulas. -/
@[expose] def symmetricSet : Set Copula :=
  {C : Copula | C.IsExchangeable}

/-- Membership characterization for `symmetricSet`. -/
@[simp]
theorem mem_symmetricSet_iff {C : Copula} : C ∈ symmetricSet ↔ C.IsExchangeable :=
  Iff.rfl

/-- The set `ℛ` of radially symmetric bivariate copulas. -/
@[expose] def radiallySymmetricSet : Set Copula :=
  {C : Copula | C.IsRadiallySymmetric}

/-- Membership characterization for `radiallySymmetricSet`. -/
@[simp]
theorem mem_radiallySymmetricSet_iff {C : Copula} :
    C ∈ radiallySymmetricSet ↔ C.IsRadiallySymmetric :=
  Iff.rfl

/-- The **symmetrized copula** `C_S = (C + C^T) / 2` of a bivariate copula `C`. -/
@[expose] def symmetrize (C : Copula) : Copula :=
  Copula.mix halfUnit C C.swap

/-- Definitional unfolding of `symmetrize`. -/
theorem symmetrize_def (C : Copula) :
    symmetrize C = Copula.mix halfUnit C C.swap := rfl

/-- Pointwise evaluation of `symmetrize C`. -/
@[simp]
theorem symmetrize_apply (C : Copula) (u v : unitInterval) :
    symmetrize C u v = (C u v + C v u) / 2 := by
  simp only [symmetrize_def, Copula.mix_apply, Copula.swap_apply, halfUnit]
  ring

/-- The **radial symmetrized copula** `C_R = (C + Ĉ) / 2` of a bivariate copula `C`. -/
@[expose] def radialSymmetrize (C : Copula) : Copula :=
  Copula.mix halfUnit C C.survival

/-- Definitional unfolding of `radialSymmetrize`. -/
theorem radialSymmetrize_def (C : Copula) :
    radialSymmetrize C = Copula.mix halfUnit C C.survival := rfl

/-- Pointwise evaluation of `radialSymmetrize C`. -/
@[simp]
theorem radialSymmetrize_apply (C : Copula) (u v : unitInterval) :
    radialSymmetrize C u v = (C u v + C.survival u v) / 2 := by
  simp only [radialSymmetrize_def, Copula.mix_apply, halfUnit]
  ring

/-- The uniform-norm **asymmetry measure** `μ(C) = ‖(C - C^T) / 2‖` of a bivariate copula `C`. -/
@[expose] def asymmetryMeasure (C : Copula) : ℝ :=
  C.nonExchangeability / 2

/-- Definitional unfolding of `asymmetryMeasure`. -/
theorem asymmetryMeasure_def (C : Copula) :
    asymmetryMeasure C = C.nonExchangeability / 2 := rfl

/-- The uniform-norm **radial asymmetry measure** `ν(C) = ‖(C - Ĉ) / 2‖` of a bivariate copula
`C`. -/
@[expose] def radialAsymmetryMeasure (C : Copula) : ℝ :=
  C.radialAsymmetry / 2

/-- Definitional unfolding of `radialAsymmetryMeasure`. -/
theorem radialAsymmetryMeasure_def (C : Copula) :
    radialAsymmetryMeasure C = C.radialAsymmetry / 2 := rfl

/-- The **concordance functional** `𝒬(C₁, C₂) = 4 ∫_{𝕀²} C₁(u, v) dC₂(u, v) - 1`. -/
@[expose] def concordanceQ (C₁ C₂ : Copula) : ℝ :=
  4 * (∫ z : ℝ × ℝ, C₁.cdf z.1 z.2 ∂C₂.measure) - 1

/-- Definitional unfolding of `concordanceQ`. -/
theorem concordanceQ_def (C₁ C₂ : Copula) :
    concordanceQ C₁ C₂ = 4 * (∫ z : ℝ × ℝ, C₁.cdf z.1 z.2 ∂C₂.measure) - 1 := rfl

/-- **Kendall's tau** `τ(C) = 𝒬(C, C)` of a bivariate copula `C`. -/
@[expose] def kendallTauCopula (C : Copula) : ℝ :=
  concordanceQ C C

/-- Definitional unfolding of `kendallTauCopula`. -/
theorem kendallTauCopula_def (C : Copula) :
    kendallTauCopula C = concordanceQ C C := rfl

/-- `kendallTauCopula C` coincides with the measure-theoretic Kendall's `τ` of `C.measure`. -/
theorem kendallTauCopula_eq_kendallTau_measure (C : Copula) :
    kendallTauCopula C = kendallTau C.measure := by
  rw [kendallTauCopula_def, concordanceQ_def,
    kendallTau_eq_four_mul_integral_jointCdf_sub_one C.measure]
  congr 2
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  exact (C.jointCdf_measure z.1 z.2).symm

/-- **Spearman's rho** `ρ(C) = 3 𝒬(C, Π)` of a bivariate copula `C`. -/
@[expose] def spearmanRhoCopula (C : Copula) : ℝ :=
  3 * concordanceQ C Copula.indep

/-- Definitional unfolding of `spearmanRhoCopula`. -/
theorem spearmanRhoCopula_def (C : Copula) :
    spearmanRhoCopula C = 3 * concordanceQ C Copula.indep := rfl

/-- `spearmanRhoCopula C` coincides with `C.spearmanRho`. -/
theorem spearmanRhoCopula_eq_spearmanRho (C : Copula) :
    spearmanRhoCopula C = C.spearmanRho := by
  have hprod : (volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1)) =
      volume.restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_restrict]
  rw [spearmanRhoCopula_def, concordanceQ_def, Copula.measure_indep,
    Copula.spearmanRho_eq_setIntegral, unitUniformMeasure_def, hprod]
  ring

/-- **Gini's gamma** `γ(C) = 𝒬(C, M) + 𝒬(C, W)` of a bivariate copula `C`. -/
@[expose] def giniGamma (C : Copula) : ℝ :=
  concordanceQ C Copula.frechetUpper + concordanceQ C Copula.frechetLower

/-- Definitional unfolding of `giniGamma`. -/
theorem giniGamma_def (C : Copula) :
    giniGamma C = concordanceQ C Copula.frechetUpper + concordanceQ C Copula.frechetLower := rfl

/-- **Blomqvist's beta** `β(C) = 4 C(1/2, 1/2) - 1` of a bivariate copula `C`. -/
@[expose] def blomqvistBetaCopula (C : Copula) : ℝ :=
  C.blomqvistBeta

/-- Definitional unfolding of `blomqvistBetaCopula`. -/
theorem blomqvistBetaCopula_def (C : Copula) :
    blomqvistBetaCopula C = C.blomqvistBeta := rfl

/-- Pointwise evaluation formula `β(C) = 4 C(1/2, 1/2) - 1`. -/
theorem blomqvistBetaCopula_eq (C : Copula) :
    blomqvistBetaCopula C = 4 * C halfUnit halfUnit - 1 :=
  C.blomqvistBeta_def

/-- Algebraic identity `2 - (1 - C(t, t)) / (1 - t) = C.upperTailQuotient t` for `t ∈ (0, 1)`. -/
theorem upperTailQuotient_eq_two_sub (C : Copula) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    2 - (1 - C.cdf t t) / (1 - t) = C.upperTailQuotient t := by
  rw [C.upperTailQuotient_def]
  have hne : 1 - t ≠ 0 := sub_ne_zero.mpr ht.2.ne'
  field_simp [hne]
  ring

/-- **Tail dependence limit characterization**: `C` has upper tail-dependence parameter `c` iff
`2 - (1 - C(t, t)) / (1 - t) → c` as `t → 1⁻` within `(0, 1)`. -/
theorem hasUpperTailDep_iff_two_sub {C : Copula} {c : ℝ} :
    C.HasUpperTailDep c ↔
      Tendsto (fun t : ℝ ↦ 2 - (1 - C.cdf t t) / (1 - t)) (𝓝[Set.Ioo 0 1] 1) (𝓝 c) := by
  rw [Copula.hasUpperTailDep_iff]
  refine tendsto_congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (upperTailQuotient_eq_two_sub C ht).symm

/-- **Lower tail dependence characterization**: `C` has lower tail-dependence parameter `c` iff
`C(t, t) / t → c` as `t → 0⁺` within `(0, 1)`. -/
theorem hasLowerTailDep_iff_quotient {C : Copula} {c : ℝ} :
    C.HasLowerTailDep c ↔
      Tendsto (fun t : ℝ ↦ C.cdf t t / t) (𝓝[Set.Ioo 0 1] 0) (𝓝 c) := by
  rw [Copula.hasLowerTailDep_iff]
  refine tendsto_congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t _
  rw [Copula.lowerTailQuotient_def]

/-- **Theorem 1.3 (lower tail dependence for continuous random variables)**: if `π` is a bivariate
probability law with atomless marginals and copula `C = sklarCopula π`, then for every
`t ∈ (0, 1)`, the joint grade-sublevel probability satisfies
`π.real {z | cdf π.fst z.1 ≤ t ∧ cdf π.snd z.2 ≤ t} / t = C.lowerTailQuotient t`, so it converges
to `c` as `t → 0⁺` whenever `C.HasLowerTailDep c`. -/
theorem sklarCopula_lower_tail_prob (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    π.real {z : ℝ × ℝ | cdf π.fst z.1 ≤ t ∧ cdf π.snd z.2 ≤ t} / t =
      (sklarCopula π).lowerTailQuotient t := by
  rw [(sklarCopula π).lowerTailQuotient_of_mem_Ioo ht,
    sklarCopula_apply π ⟨t, ⟨ht.1.le, ht.2.le⟩⟩ ⟨t, ⟨ht.1.le, ht.2.le⟩⟩]

/-- **Theorem 1.3 (upper tail dependence for continuous random variables)**: if `π` is a bivariate
probability law with atomless marginals and copula `C = sklarCopula π`, then for every
`t ∈ (0, 1)`, the joint grade-exceedance probability satisfies
`π.real {z | t < cdf π.fst z.1 ∧ t < cdf π.snd z.2} / (1 - t) = 2 - (1 - C.cdf t t) / (1 - t)`,
so it converges to `c` as `t → 1⁻` whenever `C.HasUpperTailDep c`. -/
theorem sklarCopula_upper_tail_prob (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    [NullSingletonClass π.fst] [NullSingletonClass π.snd] {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    π.real {z : ℝ × ℝ | t < cdf π.fst z.1 ∧ t < cdf π.snd z.2} / (1 - t) =
      2 - (1 - (sklarCopula π).cdf t t) / (1 - t) := by
  let u : unitInterval := ⟨t, ⟨ht.1.le, ht.2.le⟩⟩
  have h1 : π.real {z : ℝ × ℝ | cdf π.fst z.1 ≤ t} = t := by
    have heq : {z : ℝ × ℝ | cdf π.fst z.1 ≤ (u : ℝ)} =
        {z : ℝ × ℝ | cdf π.fst z.1 ≤ (u : ℝ) ∧ cdf π.snd z.2 ≤ ((1 : unitInterval) : ℝ)} := by
      ext z; simp [cdf_le_one π.snd z.2]
    simpa [u, heq] using (sklarCopula_apply π u 1).symm.trans ((sklarCopula π).one_right u)
  have h2 : π.real {z : ℝ × ℝ | cdf π.snd z.2 ≤ t} = t := by
    have heq : {z : ℝ × ℝ | cdf π.snd z.2 ≤ (u : ℝ)} =
        {z : ℝ × ℝ | cdf π.fst z.1 ≤ ((1 : unitInterval) : ℝ) ∧ cdf π.snd z.2 ≤ (u : ℝ)} := by
      ext z; simp [cdf_le_one π.fst z.1]
    simpa [u, heq] using (sklarCopula_apply π 1 u).symm.trans ((sklarCopula π).one_left u)
  have h12 : π.real {z : ℝ × ℝ | cdf π.fst z.1 ≤ t ∧ cdf π.snd z.2 ≤ t} =
      (sklarCopula π).cdf t t := by
    rw [(sklarCopula π).cdf_of_mem_Icc ⟨ht.1.le, ht.2.le⟩ ⟨ht.1.le, ht.2.le⟩]
    simp
  let A : Set (ℝ × ℝ) := {z : ℝ × ℝ | cdf π.fst z.1 ≤ t}
  let B : Set (ℝ × ℝ) := {z : ℝ × ℝ | cdf π.snd z.2 ≤ t}
  have hA : MeasurableSet A :=
    measurableSet_le ((monotone_cdf π.fst).measurable.comp measurable_fst) measurable_const
  have hB : MeasurableSet B :=
    measurableSet_le ((monotone_cdf π.snd).measurable.comp measurable_snd) measurable_const
  have hcompl : {z : ℝ × ℝ | t < cdf π.fst z.1 ∧ t < cdf π.snd z.2} = (A ∪ B)ᶜ := by
    ext z
    simp only [A, B, mem_compl_iff, mem_union, Set.mem_ofPred_eq, not_or, not_le]
  have hunion : π.real (A ∪ B) = t + t - (sklarCopula π).cdf t t := by
    have h := measureReal_union_add_inter (μ := π) (s := A) hB
    have hA' : π.real A = t := h1
    have hB' : π.real B = t := h2
    have hAB' : π.real (A ∩ B) = (sklarCopula π).cdf t t := h12
    linarith
  have hprob : π.real (A ∪ B)ᶜ = 1 - 2 * t + (sklarCopula π).cdf t t := by
    rw [measureReal_compl (hA.union hB), probReal_univ, hunion]
    ring
  rw [hcompl, hprob, upperTailQuotient_eq_two_sub (sklarCopula π) ht,
    (sklarCopula π).upperTailQuotient_def]

/-! ### Marshall–Olkin Copula Family -/

/-- Underlying function `C_{α, β}(u, v) = min(u^{1 - α} v, u v^{1 - β})` of the Marshall–Olkin
copula family. -/
@[expose] def marshallOlkinFun (α β : ℝ) (u v : unitInterval) : ℝ :=
  min ((u : ℝ) ^ (1 - α) * (v : ℝ)) ((u : ℝ) * (v : ℝ) ^ (1 - β))

private lemma two_increasing_min_mul {a b : ℝ → ℝ}
    (ha0 : ∀ x, 0 ≤ x → 0 ≤ a x) (hb0 : ∀ y, 0 ≤ y → 0 ≤ b y)
    (ha_mono : ∀ {x₁ x₂}, 0 ≤ x₁ → x₁ ≤ x₂ → a x₁ ≤ a x₂)
    (hb_mono : ∀ {y₁ y₂}, 0 ≤ y₁ → y₁ ≤ y₂ → b y₁ ≤ b y₂)
    (ha_sub : ∀ {x₁ x₂}, 0 ≤ x₁ → x₁ ≤ x₂ → a x₂ * x₁ ≤ a x₁ * x₂)
    (hb_sub : ∀ {y₁ y₂}, 0 ≤ y₁ → y₁ ≤ y₂ → b y₂ * y₁ ≤ b y₁ * y₂)
    {u₁ u₂ v₁ v₂ : ℝ} (hu0 : 0 ≤ u₁) (hu : u₁ ≤ u₂) (hv0 : 0 ≤ v₁) (hv : v₁ ≤ v₂) :
    0 ≤ min (a u₂ * v₂) (u₂ * b v₂) - min (a u₂ * v₁) (u₂ * b v₁) -
      min (a u₁ * v₂) (u₁ * b v₂) + min (a u₁ * v₁) (u₁ * b v₁) := by
  have hu₂0 : 0 ≤ u₂ := hu0.trans hu
  have hv₂0 : 0 ≤ v₂ := hv0.trans hv
  rcases le_total (a u₂ * v₂) (u₂ * b v₂) with h22 | h22 <;>
    rcases le_total (a u₁ * v₁) (u₁ * b v₁) with h11 | h11
  · rw [min_eq_left h22, min_eq_left h11]
    have h21 : min (a u₂ * v₁) (u₂ * b v₁) ≤ a u₂ * v₁ := min_le_left _ _
    have h12 : min (a u₁ * v₂) (u₁ * b v₂) ≤ a u₁ * v₂ := min_le_left _ _
    have hprod : 0 ≤ (a u₂ - a u₁) * (v₂ - v₁) :=
      mul_nonneg (sub_nonneg.mpr (ha_mono hu0 hu)) (sub_nonneg.mpr hv)
    linarith
  · rw [min_eq_left h22, min_eq_right h11]
    have h21 : min (a u₂ * v₁) (u₂ * b v₁) ≤ a u₂ * v₁ := min_le_left _ _
    have h12 : min (a u₁ * v₂) (u₁ * b v₂) ≤ u₁ * b v₂ := min_le_right _ _
    rcases eq_or_lt_of_le hv0 with hveq0 | hv1_pos
    · have h12' : min (a u₁ * v₂) (u₁ * b v₂) ≤ a u₁ * v₂ := min_le_left _ _
      have hau : 0 ≤ (a u₂ - a u₁) * v₂ :=
        mul_nonneg (sub_nonneg.mpr (ha_mono hu0 hu)) hv₂0
      rw [← hveq0] at h21 h11 ⊢
      simp only [mul_zero] at h21 h11 ⊢
      rcases eq_or_lt_of_le hu0 with hueq0 | hu1_pos
      · rw [← hueq0] at h12 ⊢
        simp only [zero_mul] at h12 ⊢
        have ha2 : 0 ≤ a u₂ * v₂ := mul_nonneg (ha0 u₂ hu₂0) hv₂0
        linarith
      · have hb0_eq : b 0 = 0 := by nlinarith [hb0 0 le_rfl]
        simp only [hb0_eq, mul_zero, min_self] at h21 ⊢
        linarith
    · have hkey1 : (b v₂ - b v₁) * v₁ ≤ b v₁ * (v₂ - v₁) := by
        have := hb_sub hv0 hv; linarith
      have hkey2 : (u₁ * (b v₂ - b v₁)) * v₁ ≤ (a u₂ * (v₂ - v₁)) * v₁ := by
        calc (u₁ * (b v₂ - b v₁)) * v₁ = u₁ * ((b v₂ - b v₁) * v₁) := by ring
          _ ≤ u₁ * (b v₁ * (v₂ - v₁)) := mul_le_mul_of_nonneg_left hkey1 hu0
          _ = (u₁ * b v₁) * (v₂ - v₁) := by ring
          _ ≤ (a u₁ * v₁) * (v₂ - v₁) :=
            mul_le_mul_of_nonneg_right h11 (sub_nonneg.mpr hv)
          _ ≤ (a u₂ * v₁) * (v₂ - v₁) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (ha_mono hu0 hu) hv0) (sub_nonneg.mpr hv)
          _ = (a u₂ * (v₂ - v₁)) * v₁ := by ring
      have hkey : u₁ * (b v₂ - b v₁) ≤ a u₂ * (v₂ - v₁) :=
        le_of_mul_le_mul_right hkey2 hv1_pos
      linarith
  · rw [min_eq_right h22, min_eq_left h11]
    have h21 : min (a u₂ * v₁) (u₂ * b v₁) ≤ a u₂ * v₁ := min_le_left _ _
    have h12 : min (a u₁ * v₂) (u₁ * b v₂) ≤ u₁ * b v₂ := min_le_right _ _
    rcases eq_or_lt_of_le hu0 with hueq0 | hu1_pos
    · have h21' : min (a u₂ * v₁) (u₂ * b v₁) ≤ u₂ * b v₁ := min_le_right _ _
      have hbv : 0 ≤ u₂ * (b v₂ - b v₁) :=
        mul_nonneg hu₂0 (sub_nonneg.mpr (hb_mono hv0 hv))
      rw [← hueq0] at h12 h11 ⊢
      simp only [zero_mul] at h12 h11 ⊢
      rcases eq_or_lt_of_le hv0 with hveq0 | hv1_pos
      · rw [← hveq0] at h21 ⊢
        simp only [mul_zero] at h21 ⊢
        have hb2 : 0 ≤ u₂ * b v₂ := mul_nonneg hu₂0 (hb0 v₂ hv₂0)
        linarith
      · have ha0_eq : a 0 = 0 := by nlinarith [ha0 0 le_rfl]
        simp only [ha0_eq, zero_mul, min_self] at h12 ⊢
        linarith
    · have hkey1 : (a u₂ - a u₁) * u₁ ≤ a u₁ * (u₂ - u₁) := by
        have := ha_sub hu0 hu; linarith
      have hkey2 : ((a u₂ - a u₁) * v₁) * u₁ ≤ ((u₂ - u₁) * b v₂) * u₁ := by
        calc ((a u₂ - a u₁) * v₁) * u₁ = ((a u₂ - a u₁) * u₁) * v₁ := by ring
          _ ≤ (a u₁ * (u₂ - u₁)) * v₁ := mul_le_mul_of_nonneg_right hkey1 hv0
          _ = (a u₁ * v₁) * (u₂ - u₁) := by ring
          _ ≤ (u₁ * b v₁) * (u₂ - u₁) :=
            mul_le_mul_of_nonneg_right h11 (sub_nonneg.mpr hu)
          _ ≤ (u₁ * b v₂) * (u₂ - u₁) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (hb_mono hv0 hv) hu0) (sub_nonneg.mpr hu)
          _ = ((u₂ - u₁) * b v₂) * u₁ := by ring
      have hkey : (a u₂ - a u₁) * v₁ ≤ (u₂ - u₁) * b v₂ :=
        le_of_mul_le_mul_right hkey2 hu1_pos
      linarith
  · rw [min_eq_right h22, min_eq_right h11]
    have h21 : min (a u₂ * v₁) (u₂ * b v₁) ≤ u₂ * b v₁ := min_le_right _ _
    have h12 : min (a u₁ * v₂) (u₁ * b v₂) ≤ u₁ * b v₂ := min_le_right _ _
    have hprod : 0 ≤ (u₂ - u₁) * (b v₂ - b v₁) :=
      mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr (hb_mono hv0 hv))
    linarith

private lemma rpow_one_sub_sub {γ x₁ x₂ : ℝ} (hγ0 : 0 ≤ γ)
    (hx0 : 0 ≤ x₁) (hx : x₁ ≤ x₂) :
    x₂ ^ (1 - γ) * x₁ ≤ x₁ ^ (1 - γ) * x₂ := by
  rcases eq_or_lt_of_le hx0 with rfl | hx1_pos
  · simp only [mul_zero]
    exact mul_nonneg (Real.rpow_nonneg le_rfl _) hx
  · have hx2_pos : 0 < x₂ := hx1_pos.trans_le hx
    have hratio_le : x₁ / x₂ ≤ 1 := (div_le_one hx2_pos).mpr hx
    have hrpow_le : (x₁ / x₂) ^ γ ≤ 1 := Real.rpow_le_one (div_nonneg hx0 hx2_pos.le) hratio_le hγ0
    have hmul : x₂ ^ (1 - γ) * x₁ = (x₁ ^ (1 - γ) * x₂) * (x₁ / x₂) ^ γ := by
      rw [Real.div_rpow hx0 hx2_pos.le]
      have hx1_split : x₁ ^ (1 - γ) * x₁ ^ γ = x₁ := by
        rw [← Real.rpow_add hx1_pos, sub_add_cancel, Real.rpow_one]
      have hx2_split : x₂ ^ (1 - γ) * x₂ ^ γ = x₂ := by
        rw [← Real.rpow_add hx2_pos, sub_add_cancel, Real.rpow_one]
      have hx2_ne : x₂ ^ γ ≠ 0 := (Real.rpow_pos_of_pos hx2_pos _).ne'
      field_simp [hx2_ne]
      calc x₂ ^ (1 - γ) * x₁ * x₂ ^ γ = (x₂ ^ (1 - γ) * x₂ ^ γ) * x₁ := by ring
        _ = x₂ * x₁ := by rw [hx2_split]
        _ = x₁ * x₂ := mul_comm x₂ x₁
        _ = (x₁ ^ (1 - γ) * x₁ ^ γ) * x₂ := by rw [hx1_split]
        _ = x₁ ^ (1 - γ) * x₂ * x₁ ^ γ := by ring
    rw [hmul]
    exact mul_le_of_le_one_right
      (mul_nonneg (Real.rpow_nonneg hx0 _) hx2_pos.le) hrpow_le

/-- For `α, β ∈ [0, 1]`, `marshallOlkinFun α β` satisfies the bivariate copula axioms. -/
theorem isCopula_marshallOlkin {α β : ℝ} (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) :
    IsCopula (marshallOlkinFun α β) := by
  rw [isCopula_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro u
    simp only [marshallOlkinFun, Set.Icc.coe_zero, mul_zero]
    exact min_eq_left (mul_nonneg u.2.1 (Real.rpow_nonneg le_rfl _))
  · intro v
    simp only [marshallOlkinFun, Set.Icc.coe_zero, zero_mul]
    exact min_eq_right (mul_nonneg (Real.rpow_nonneg le_rfl _) v.2.1)
  · intro u
    simp only [marshallOlkinFun, Set.Icc.coe_one, mul_one, Real.one_rpow]
    rcases eq_or_lt_of_le u.2.1 with hu0 | hu_pos
    · rw [← hu0]
      exact min_eq_right (Real.rpow_nonneg le_rfl _)
    · have hle : (u : ℝ) ≤ (u : ℝ) ^ (1 - α) := by
        conv_lhs => rw [← Real.rpow_one (u : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_ge hu_pos u.2.2 (by linarith [hα.1])
      exact min_eq_right hle
  · intro v
    simp only [marshallOlkinFun, Set.Icc.coe_one, one_mul, Real.one_rpow]
    rcases eq_or_lt_of_le v.2.1 with hv0 | hv_pos
    · rw [← hv0]
      exact min_eq_left (Real.rpow_nonneg le_rfl _)
    · have hle : (v : ℝ) ≤ (v : ℝ) ^ (1 - β) := by
        conv_lhs => rw [← Real.rpow_one (v : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_ge hv_pos v.2.2 (by linarith [hβ.1])
      exact min_eq_left hle
  · intro u₁ u₂ v₁ v₂ hu hv
    exact two_increasing_min_mul
      (fun x hx ↦ Real.rpow_nonneg hx _)
      (fun y hy ↦ Real.rpow_nonneg hy _)
      (fun hx0 hx ↦ Real.rpow_le_rpow hx0 hx (by linarith [hα.2]))
      (fun hy0 hy ↦ Real.rpow_le_rpow hy0 hy (by linarith [hβ.2]))
      (fun hx0 hx ↦ rpow_one_sub_sub hα.1 hx0 hx)
      (fun hy0 hy ↦ rpow_one_sub_sub hβ.1 hy0 hy)
      u₁.2.1 hu v₁.2.1 hv

/-- The **Marshall–Olkin copula** `C_{α, β}(u, v) = min(u^{1 - α} v, u v^{1 - β})` for parameters
`α, β ∈ [0, 1]`. -/
@[expose] def marshallOlkinCopula (α β : ℝ) (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1) :
    Copula :=
  Copula.ofIsCopula (marshallOlkinFun α β) (isCopula_marshallOlkin hα hβ)

/-- Pointwise evaluation of `marshallOlkinCopula`. -/
@[simp]
theorem marshallOlkinCopula_apply (α β : ℝ) (hα : α ∈ Set.Icc 0 1) (hβ : β ∈ Set.Icc 0 1)
    (u v : unitInterval) :
    marshallOlkinCopula α β hα hβ u v =
      min ((u : ℝ) ^ (1 - α) * (v : ℝ)) ((u : ℝ) * (v : ℝ) ^ (1 - β)) :=
  Copula.ofIsCopula_apply _ _ u v

end Papers.arxiv_2106_14240
