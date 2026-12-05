module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rukuang Huang, "A Phase Transition
   Phenomenon for Ruin Probabilities in a Network of Agents and Objects", arXiv:2104.05041,
   https://arxiv.org/abs/2104.05041. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.SteinMethod.NormalEquation.Regularity
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.Probability.SteinMethod.NormalEquation.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2104_05041.SteinConcentration
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

import Papers.arxiv_2104_05041.SteinRampBound

/-!
# Stein's Berry–Esseen Inequality with Explicit Constant 9.4

Formalizes the Berry–Esseen normal approximation inequality of Chen, Goldstein, and Shao
(2011, Theorem 3.6, p. 54) used in Section 3 (``, Theorem 3.1
``, `\eqref{thebound}`) of Rukuang Huang, *A Phase Transition Phenomenon for
Ruin Probabilities in a Network of Agents and Objects* (`arXiv:2104.05041`):

For independent centered real random variables `(Z_j)_{j=1}^d` with unit variance sum
`∑_{j=1}^d 𝔼[Z_j^2] = 1` and finite third absolute moments,
`sup_{z ∈ ℝ} |ℙ(∑_{j=1}^d Z_j ≤ z) - Φ(z)| ≤ (47 / 5) * ∑_{j=1}^d 𝔼[|Z_j|^3]` (`9.4`).

## Main declarations

* `Papers.arxiv_2104_05041.chen_goldstein_shao_berryEsseen_le`: Stein's Berry–Esseen inequality
  with explicit constant `47 / 5` (`9.4`).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2104_05041

/-- **Stein's Berry–Esseen inequality** (Chen, Goldstein, and Shao 2011, Theorem 3.6, p. 54):
for independent centered real random variables `(Z_j)_{j=1}^d` with unit variance sum
`∑_{j=1}^d 𝔼[Z_j^2] = 1` and finite third absolute moments,
`|ℙ(∑_{j=1}^d Z_j ≤ z) - Φ(z)| ≤ (47 / 5) * ∑_{j=1}^d 𝔼[|Z_j|^3]` (`9.4`) for every `z ∈ ℝ`. -/
theorem chen_goldstein_shao_berryEsseen_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d : ℕ} {Z : Fin d → Ω → ℝ}
    (hindep : iIndepFun Z P) (hmeas : ∀ j, Measurable (Z j))
    (hmean : ∀ j, ∫ ω, Z j ω ∂P = 0)
    (h3 : ∀ j, Integrable (fun ω ↦ |Z j ω| ^ 3) P)
    (hvar : ∑ j : Fin d, ∫ ω, Z j ω ^ 2 ∂P = 1) (z : ℝ) :
    |P.real {ω | ∑ j : Fin d, Z j ω ≤ z} - cdf (gaussianReal 0 1) z| ≤
      (47 / 5 : ℝ) * ∑ j : Fin d, ∫ ω, |Z j ω| ^ 3 ∂P := by
  set γ : ℝ := ∑ j : Fin d, ∫ ω, |Z j ω| ^ 3 ∂P
  have hγ_nonneg : 0 ≤ γ :=
    Finset.sum_nonneg fun j _ ↦ integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg _) 3
  rcases eq_or_lt_of_le hγ_nonneg with hγ_zero | hγ_pos
  · exfalso
    have hsum_zero : ∑ j : Fin d, ∫ ω, Z j ω ^ 2 ∂P = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hm3j_le : ∫ ω, |Z j ω| ^ 3 ∂P ≤ γ :=
        Finset.single_le_sum (f := fun k : Fin d ↦ ∫ ω, |Z k ω| ^ 3 ∂P)
          (fun k _ ↦ integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg _) 3) (Finset.mem_univ j)
      have hm3j_nn : 0 ≤ ∫ ω, |Z j ω| ^ 3 ∂P := integral_nonneg fun ω ↦ pow_nonneg (abs_nonneg _) 3
      have hm3j_zero : ∫ ω, |Z j ω| ^ 3 ∂P = 0 := by linarith
      have hlyap := integral_abs_mul_integral_sq_le_integral_abs_cube (hmeas j).aemeasurable (h3 j)
      rw [hm3j_zero] at hlyap
      have h1_nn : 0 ≤ ∫ ω, |Z j ω| ∂P := integral_nonneg fun ω ↦ abs_nonneg _
      have h2_nn : 0 ≤ ∫ ω, Z j ω ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
      rcases eq_or_lt_of_le h2_nn with hz | hpos
      · exact hz.symm
      · exfalso
        have h1_zero : ∫ ω, |Z j ω| ∂P = 0 := by nlinarith
        have h1_int : Integrable (fun ω ↦ |Z j ω|) P := by
          simpa [pow_one] using integrable_abs_pow_of_le (by omega : 1 ≤ 3)
            (hmeas j).aemeasurable (h3 j)
        have hae0 : (fun ω ↦ |Z j ω|) =ᵐ[P] 0 :=
          (integral_eq_zero_iff_of_nonneg (fun ω ↦ abs_nonneg _) h1_int).mp h1_zero
        have haesq : (fun ω ↦ Z j ω ^ 2) =ᵐ[P] 0 := by
          filter_upwards [hae0] with ω hω
          simp [abs_eq_zero.mp hω]
        have : ∫ ω, Z j ω ^ 2 ∂P = 0 := integral_eq_zero_of_ae haesq
        linarith
    linarith
  · by_cases hγ_large : 1 ≤ (47 / 5 : ℝ) * γ
    · have hp0 : 0 ≤ P.real {ω | ∑ j : Fin d, Z j ω ≤ z} := measureReal_nonneg
      have hp1 : P.real {ω | ∑ j : Fin d, Z j ω ≤ z} ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      have hc0 : 0 ≤ cdf (gaussianReal 0 1) z := cdf_nonneg _ _
      have hc1 : cdf (gaussianReal 0 1) z ≤ 1 := cdf_le_one _ _
      rw [abs_le]; constructor <;> linarith
    · push Not at hγ_large
      have hsqrt2pi : (12 / 5 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        linarith [Real.pi_gt_three]
      have hgauss_gap : ∀ a : ℝ,
          (∫ u, steinRamp a (3 * γ) u ∂gaussianReal 0 1) - cdf (gaussianReal 0 1) a ≤
            (5 / 4 : ℝ) * γ := by
        intro a
        have hg := integral_steinRamp_gaussianReal_sub_cdf_le a (by positivity : 0 < 3 * γ)
        have hdiv : (3 * γ) / Real.sqrt (2 * Real.pi) ≤ (3 * γ) / (12 / 5 : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by norm_num) hsqrt2pi
        have hfive4 : (3 * γ) / (12 / 5 : ℝ) = (5 / 4 : ℝ) * γ := by ring
        linarith
      have hupper_gen : ∀ (Y : Fin d → Ω → ℝ),
          iIndepFun Y P → (∀ j, Measurable (Y j)) → (∀ j, ∫ ω, Y j ω ∂P = 0) →
          (∀ j, Integrable (fun ω ↦ |Y j ω| ^ 3) P) →
          (∑ j : Fin d, ∫ ω, Y j ω ^ 2 ∂P = 1) →
          (∑ j : Fin d, ∫ ω, |Y j ω| ^ 3 ∂P = γ) →
          ∀ a : ℝ, P.real {ω | ∑ j : Fin d, Y j ω ≤ a} - cdf (gaussianReal 0 1) a ≤
            (47 / 5 : ℝ) * γ := by
        intro Y hY_ind hY_meas hY_mean hY_3 hY_var hY_γ a
        let SY : Ω → ℝ := fun ω ↦ ∑ j : Fin d, Y j ω
        have hSY_meas : Measurable SY := Finset.measurable_sum _ fun j _ ↦ hY_meas j
        have hE_meas : MeasurableSet {ω | SY ω ≤ a} := measurableSet_le hSY_meas measurable_const
        have hramp_int : Integrable (fun ω ↦ steinRamp a (3 * γ) (SY ω)) P :=
          (integrable_const (1 : ℝ)).mono'
            ((lipschitzWith_steinRamp a (by positivity : 0 < 3 * γ)).continuous.measurable.comp
              hSY_meas).aestronglyMeasurable
            (ae_of_all _ fun ω ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (steinRamp_nonneg a (3 * γ) _)]
              exact steinRamp_le_one a (3 * γ) _)
        have hprob_le : P.real {ω | SY ω ≤ a} ≤ ∫ ω, steinRamp a (3 * γ) (SY ω) ∂P := by
          rw [← integral_indicator_one hE_meas]
          refine integral_mono ((integrable_const (1 : ℝ)).indicator hE_meas) hramp_int fun ω ↦ ?_
          by_cases hm : SY ω ≤ a
          · simp [hm, steinRamp_eq_one_of_le (by positivity : 0 < 3 * γ) hm]
          · simp [hm, steinRamp_nonneg]
        have hramp_ub := steinRamp_upper_bound hY_ind hY_meas hY_mean hY_3 hY_var hY_γ.symm
          hγ_pos hγ_large a
        have hg_ub := hgauss_gap a
        linarith
      have hpos_side : P.real {ω | ∑ j : Fin d, Z j ω ≤ z} - cdf (gaussianReal 0 1) z ≤
          (47 / 5 : ℝ) * γ :=
        hupper_gen Z hindep hmeas hmean h3 hvar rfl z
      have hneg_side : cdf (gaussianReal 0 1) z - P.real {ω | ∑ j : Fin d, Z j ω ≤ z} ≤
          (47 / 5 : ℝ) * γ := by
        let negZ : Fin d → Ω → ℝ := fun j ω ↦ -Z j ω
        have hneg_ind : iIndepFun negZ P := hindep.comp (fun _ x ↦ -x) fun _ ↦ measurable_neg
        have hneg_meas : ∀ j, Measurable (negZ j) := fun j ↦ (hmeas j).neg
        have hneg_mean : ∀ j, ∫ ω, negZ j ω ∂P = 0 := fun j ↦ by
          dsimp only [negZ]; rw [integral_neg, hmean j, neg_zero]
        have hneg_3 : ∀ j, Integrable (fun ω ↦ |negZ j ω| ^ 3) P := fun j ↦ by
          simpa [negZ, abs_neg] using h3 j
        have hneg_var : ∑ j : Fin d, ∫ ω, negZ j ω ^ 2 ∂P = 1 := by
          simpa [negZ, neg_sq] using hvar
        have hneg_γ : ∑ j : Fin d, ∫ ω, |negZ j ω| ^ 3 ∂P = γ := by
          simp [negZ, abs_neg, γ]
        have hneg_ub := hupper_gen negZ hneg_ind hneg_meas hneg_mean hneg_3 hneg_var hneg_γ (-z)
        let W : Ω → ℝ := fun ω ↦ ∑ j : Fin d, Z j ω
        have hW_meas : Measurable W := Finset.measurable_sum _ fun j _ ↦ hmeas j
        have hcompl_W : P.real {ω | z < W ω} = 1 - P.real {ω | W ω ≤ z} := by
          have hdisj : Disjoint {ω | W ω ≤ z} {ω | z < W ω} :=
            Set.disjoint_left.mpr fun _ h1 h2 ↦
              not_lt_of_ge (show W _ ≤ z from h1) (show z < W _ from h2)
          have hunion : ({ω | W ω ≤ z} ∪ {ω | z < W ω}) = Set.univ := by
            ext ω; simp [le_or_gt]
          have hadd := measureReal_union (μ := P) hdisj (measurableSet_lt measurable_const hW_meas)
          rw [hunion, probReal_univ] at hadd
          linarith
        have hsub_neg : {ω | z < W ω} ⊆ {ω | ∑ j : Fin d, negZ j ω ≤ -z} := by
          intro ω hω
          simp only [Set.mem_ofPred_eq, W, negZ, Finset.sum_neg_distrib] at hω ⊢
          linarith
        have hm_neg : P.real {ω | z < W ω} ≤ P.real {ω | ∑ j : Fin d, negZ j ω ≤ -z} :=
          measureReal_mono hsub_neg
        have hcdf_symm : cdf (gaussianReal 0 1) (-z) = 1 - cdf (gaussianReal 0 1) z :=
          TauCeti.Probability.cdf_gaussianReal_zero_one_neg z
        linarith
      exact abs_le.mpr ⟨by linarith, hpos_side⟩

end Papers.arxiv_2104_05041
