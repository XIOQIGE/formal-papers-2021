module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Davies, Tongseok Lim, Robert J.
   McCann, "Classifying Minimum Energy States for Interacting Particles: Spherical Shells",
   arXiv:2107.11718, https://arxiv.org/abs/2107.11718, DOI: https://doi.org/10.1137/21m1455309.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2107_11718.LopesFourier
public import Papers.arxiv_2107_11718.PotentialRegularity
public import Papers.arxiv_2107_11718.ShellDisintegration

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward

/-!
# Energy Strict Convexity and Symmetry of Local Minimizers (Appendix A.2–A.3)

This module formalizes Corollaries A.2 and A.3 of Davies–Lim–McCann
(`main.tex`), building on the Fourier identity
`Papers.arxiv_2107_11718.lopes_formula` from `Papers.arxiv_2107_11718.LopesFourier`:

1. **Convexity classification (Corollary A.2)**: on centered compactly supported
   probability measures `\mathcal{P}_0(\mathbb{R}^n) \cap \mathcal{P}_c(\mathbb{R}^n)`,
   `interactionEnergy (powerKernel \alpha)` is strictly convex for `\alpha \in (2, 4)`,
   strictly concave for `\alpha \in (0, 2)`, affine (`\frac{1}{2} \int \|x\|^2\,d\mu`) for
   `\alpha = 2`, and convex for `\alpha = 4`. Combining these yields strict convexity of
   `interactionEnergy (interactionKernel \alpha \beta)` for `2 \le \alpha \le 4`,
   `0 < \beta \le 2`, `(\alpha, \beta) \ne (4, 2)`, `(\alpha, \beta) \ne (2, 2)`.
2. **Uniqueness and `$d_\infty$`-local spherical symmetry (Corollary A.3)**: compactly
   supported global minimizers of `interactionEnergy (interactionKernel \alpha \beta)` are unique
   up to translation, and for `n \ge 2`, every `$d_\infty$`-local minimizer over compactly
   supported probability measures has a spherically symmetric centered translate, proved via 2D
   planar rotations `Papers.arxiv_2107_11718.planarRot`, characteristic-function invariance,
   `MeasureTheory.Measure.ext_of_charFun`.

## Main declarations

* `Papers.arxiv_2107_11718.interactionEnergy_powerKernel_strictConvex`,
  `Papers.arxiv_2107_11718.interactionEnergy_powerKernel_strictConcave`,
  `Papers.arxiv_2107_11718.interactionEnergy_powerKernel_two_eq`,
  `Papers.arxiv_2107_11718.interactionEnergy_powerKernel_two_affine`,
  `Papers.arxiv_2107_11718.signedRpowFour_eq`,
  `Papers.arxiv_2107_11718.interactionEnergy_powerKernel_four_convex`,
  `Papers.arxiv_2107_11718.interactionEnergy_interactionKernel_strictConvex`.
* `Papers.arxiv_2107_11718.exists_eq_map_add_of_isGlobalMinimizer_interactionKernel`,
  `Papers.arxiv_2107_11718.exists_eq_map_add_of_isGlobalMinimizer_prob_interactionKernel`,
  `Papers.arxiv_2107_11718.planarRot`, `Papers.arxiv_2107_11718.planarRot_apply`,
  `Papers.arxiv_2107_11718.planarRot_symm`, `Papers.arxiv_2107_11718.planarRot_zero`,
  `Papers.arxiv_2107_11718.planarRot_add`, `Papers.arxiv_2107_11718.norm_planarRot_sub_self_le`,
  `Papers.arxiv_2107_11718.isSphericallySymmetric_of_forall_planarRot`,
  `Papers.arxiv_2107_11718.isSphericallySymmetric_centered_of_isWInftyLocalMinimizer`.

## Source correspondence

* `main.tex`:
  - Appendix A, Corollary A.2 (lines 1149–1166):
    `Papers.arxiv_2107_11718.interactionEnergy_powerKernel_strictConvex`,
    `Papers.arxiv_2107_11718.interactionEnergy_powerKernel_strictConcave`,
    `Papers.arxiv_2107_11718.interactionEnergy_powerKernel_two_eq`,
    `Papers.arxiv_2107_11718.interactionEnergy_powerKernel_two_affine`,
    `Papers.arxiv_2107_11718.interactionEnergy_powerKernel_four_convex`,
    `Papers.arxiv_2107_11718.interactionEnergy_interactionKernel_strictConvex`.
  - Appendix A, Corollary A.3 (lines 1168–1177):
    `Papers.arxiv_2107_11718.exists_eq_map_add_of_isGlobalMinimizer_interactionKernel`,
    `Papers.arxiv_2107_11718.isSphericallySymmetric_centered_of_isWInftyLocalMinimizer`.

## Formalization notes

* Depends on `Papers.arxiv_2107_11718.lopes_formula` with the corrected constant
  `Papers.arxiv_2107_11718.lopesConstant` (see Note 1 in
  `Papers.arxiv_2107_11718.LopesFourier` and `README.md#formalization-notes`).
-/

public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal RealInnerProductSpace FourierTransform Topology

namespace Papers.arxiv_2107_11718

/-! ### Section 1: Corollary A.2 — Convexity classification on centered compactly supported laws -/

section StrictConvexity

private lemma hasCompactSupportMeasure_mix {n : ℕ} {μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin n))}
    (h₀ : HasCompactSupportMeasure μ₀) (h₁ : HasCompactSupportMeasure μ₁)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    HasCompactSupportMeasure (ENNReal.ofReal (1 - t) • μ₀ + ENNReal.ofReal t • μ₁) := by
  have := h₀.isProbabilityMeasure
  have := h₁.isProbabilityMeasure
  have hprob : IsProbabilityMeasure (ENNReal.ofReal (1 - t) • μ₀ + ENNReal.ofReal t • μ₁) := by
    refine ⟨?_⟩
    simp only [add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht1) ht0]
    norm_num
  rw [hasCompactSupportMeasure_iff_exists_isCompact]
  refine ⟨hprob, μ₀.support ∪ μ₁.support, h₀.isCompact_support.union h₁.isCompact_support, ?_⟩
  simp only [add_apply, smul_apply, smul_eq_mul]
  have hnull0 : μ₀ (μ₀.support ∪ μ₁.support)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr Set.subset_union_left) h₀.measure_compl_support
  have hnull1 : μ₁ (μ₀.support ∪ μ₁.support)ᶜ = 0 :=
    measure_mono_null (Set.compl_subset_compl.mpr Set.subset_union_right) h₁.measure_compl_support
  rw [hnull0, hnull1, mul_zero, mul_zero, add_zero]

private lemma interactionEnergy_mix_eq {n : ℕ} {W : EuclideanSpace ℝ (Fin n) → ℝ}
    (hW_cont : Continuous W) (hW_even : ∀ z, W (-z) = W z)
    {μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin n))}
    (h₀ : HasCompactSupportMeasure μ₀) (h₁ : HasCompactSupportMeasure μ₁)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    interactionEnergy W (ENNReal.ofReal (1 - t) • μ₀ + ENNReal.ofReal t • μ₁) =
      (((1 - t) * (∫ z, W (z.1 - z.2) ∂(μ₀.prod μ₀)) / 2 +
          t * (∫ z, W (z.1 - z.2) ∂(μ₁.prod μ₁)) / 2 -
          t * (1 - t) / 2 * ((∫ z, W (z.1 - z.2) ∂(μ₀.prod μ₀)) -
            2 * (∫ z, W (z.1 - z.2) ∂(μ₀.prod μ₁)) +
            (∫ z, W (z.1 - z.2) ∂(μ₁.prod μ₁))) : ℝ) : EReal) := by
  have := h₀.isProbabilityMeasure
  have := h₁.isProbabilityMeasure
  have hmix_s := hasCompactSupportMeasure_mix h₀ h₁ ht0 ht1
  have hf_cont : Continuous (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      W (z.1 - z.2)) := hW_cont.comp (continuous_fst.sub continuous_snd)
  have hint_mix : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      W (z.1 - z.2)) ((ENNReal.ofReal (1 - t) • μ₀ + ENNReal.ofReal t • μ₁).prod
        (ENNReal.ofReal (1 - t) • μ₀ + ENNReal.ofReal t • μ₁)) :=
    integrable_continuous_prod hmix_s hmix_s hf_cont
  have hint00 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      W (z.1 - z.2)) (μ₀.prod μ₀) := integrable_continuous_prod h₀ h₀ hf_cont
  have hint01 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      W (z.1 - z.2)) (μ₀.prod μ₁) := integrable_continuous_prod h₀ h₁ hf_cont
  have hint10 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      W (z.1 - z.2)) (μ₁.prod μ₀) := integrable_continuous_prod h₁ h₀ hf_cont
  have hint11 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      W (z.1 - z.2)) (μ₁.prod μ₁) := integrable_continuous_prod h₁ h₁ hf_cont
  have hsym : ∫ z, W (z.1 - z.2) ∂(μ₁.prod μ₀) = ∫ z, W (z.1 - z.2) ∂(μ₀.prod μ₁) := by
    rw [← Measure.prod_swap, integral_map measurable_swap.aemeasurable hf_cont.aestronglyMeasurable]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    dsimp only [Prod.swap]
    rw [show z.2 - z.1 = -(z.1 - z.2) by abel, hW_even]
  have := hmix_s.isProbabilityMeasure
  let c0 : ℝ≥0∞ := ENNReal.ofReal (1 - t)
  let c1 : ℝ≥0∞ := ENNReal.ofReal t
  have hprod : (c0 • μ₀ + c1 • μ₁).prod (c0 • μ₀ + c1 • μ₁) =
      ((c0 * c0) • (μ₀.prod μ₀) + (c1 * c0) • (μ₁.prod μ₀)) +
        ((c0 * c1) • (μ₀.prod μ₁) + (c1 * c1) • (μ₁.prod μ₁)) := by
    simp only [Measure.add_prod, Measure.prod_add, Measure.prod_smul_left, Measure.prod_smul_right,
      smul_add, smul_smul, mul_comm c0 c1]
  have hc_ne : ∀ a b : ℝ, ENNReal.ofReal a * ENNReal.ofReal b ≠ ⊤ := fun _ _ ↦
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne
  rw [interactionEnergy_of_integrable hint_mix]
  rw [show (c0 • μ₀ + c1 • μ₁) = (ENNReal.ofReal (1 - t) • μ₀ + ENNReal.ofReal t • μ₁) from rfl]
  congr 1
  rw [hprod, integral_add_measure
      ((hint00.smul_measure (hc_ne _ _)).add_measure (hint10.smul_measure (hc_ne _ _)))
      ((hint01.smul_measure (hc_ne _ _)).add_measure (hint11.smul_measure (hc_ne _ _))),
    integral_add_measure (hint00.smul_measure (hc_ne _ _)) (hint10.smul_measure (hc_ne _ _)),
    integral_add_measure (hint01.smul_measure (hc_ne _ _)) (hint11.smul_measure (hc_ne _ _))]
  simp only [integral_smul_measure, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht1), ENNReal.toReal_ofReal ht0, smul_eq_mul, hsym]
  ring

private lemma lopes_fourier_integral_pos_of_ne {n : ℕ} [NeZero n] {α : ℝ}
    (hα : α ∈ Ioo 0 2 ∪ Ioo 2 4)
    {μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin n))}
    (h₀c : IsCentered μ₀) (h₀s : HasCompactSupportMeasure μ₀)
    (h₁c : IsCentered μ₁) (h₁s : HasCompactSupportMeasure μ₁)
    (hne : μ₀ ≠ μ₁) :
    0 < ∫ ξ, ‖ξ‖ ^ (-α - (n : ℝ)) * ‖signedFourierDiff μ₀ μ₁ ξ‖ ^ 2 := by
  have := h₀s.isProbabilityMeasure
  have := h₁s.isProbabilityMeasure
  have hint := integrable_lopesFourierIntegrand hα h₀c h₀s h₁c h₁s
  have hnonneg : ∀ ξ : EuclideanSpace ℝ (Fin n),
      0 ≤ ‖ξ‖ ^ (-α - (n : ℝ)) * ‖signedFourierDiff μ₀ μ₁ ξ‖ ^ 2 :=
    fun ξ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg ξ) _) (sq_nonneg _)
  have hge : 0 ≤ ∫ ξ, ‖ξ‖ ^ (-α - (n : ℝ)) * ‖signedFourierDiff μ₀ μ₁ ξ‖ ^ 2 :=
    integral_nonneg hnonneg
  refine lt_of_le_of_ne hge (fun hzero ↦ hne ?_)
  have hae := (integral_eq_zero_iff_of_nonneg_ae (.of_forall hnonneg) hint).mp hzero.symm
  have hopen : IsOpen {ξ : EuclideanSpace ℝ (Fin n) | ξ ≠ 0 ∧ signedFourierDiff μ₀ μ₁ ξ ≠ 0} :=
    isOpen_ne.inter (isOpen_ne.preimage (continuous_signedFourierDiff μ₀ μ₁))
  have hnull : volume {ξ : EuclideanSpace ℝ (Fin n) |
      ξ ≠ 0 ∧ signedFourierDiff μ₀ μ₁ ξ ≠ 0} = 0 := by
    refine measure_mono_null (fun ξ hξ ↦ ?_) hae
    simp only [Set.mem_ofPred_eq] at hξ ⊢
    change ‖ξ‖ ^ (-α - (n : ℝ)) * ‖signedFourierDiff μ₀ μ₁ ξ‖ ^ 2 ≠ 0
    exact mul_ne_zero (Real.rpow_pos_of_pos (norm_pos_iff.mpr hξ.1) _).ne'
      (pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ.2))
  refine eq_of_signedFourierDiff_eq_zero fun ξ ↦ ?_
  by_cases hξ : ξ = 0
  · subst hξ; exact signedFourierDiff_zero_arg μ₀ μ₁
  · by_contra hne_xi
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen ξ ⟨hξ, hne_xi⟩
    have hvol_pos : 0 < volume (Metric.ball ξ r) := by
      rw [EuclideanSpace.volume_ball]
      refine ENNReal.mul_pos (pow_ne_zero _ (ENNReal.ofReal_pos.mpr hr).ne') ?_
      exact (ENNReal.ofReal_pos.mpr (div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) _)
        (Real.Gamma_pos_of_pos (by positivity)))).ne'
    exact hvol_pos.ne' (measure_mono_null hball hnull)

private lemma interactionEnergy_powerKernel_eq {n : ℕ} {α : ℝ} (hα : 0 < α)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} (hμ : HasCompactSupportMeasure μ) :
    interactionEnergy (powerKernel α) μ =
      (((∫ z, ‖z.1 - z.2‖ ^ α ∂(μ.prod μ)) / (2 * α) : ℝ) : EReal) := by
  have hf : Continuous (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      powerKernel α (z.1 - z.2)) :=
    (continuous_powerKernel hα.le).comp (continuous_fst.sub continuous_snd)
  rw [interactionEnergy_of_integrable (integrable_continuous_prod hμ hμ hf)]
  congr 1
  simp only [powerKernel_apply, integral_div]
  ring

/-- **case `2 < α < 4`.** On centered compactly
supported probability measures, `interactionEnergy (powerKernel α)` is strictly convex for
`2 < α < 4`. -/
theorem interactionEnergy_powerKernel_strictConvex {n : ℕ} [NeZero n] {α : ℝ}
    (hα : α ∈ Ioo 2 4) {μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin n))}
    (h₀c : IsCentered μ₀) (h₀s : HasCompactSupportMeasure μ₀)
    (h₁c : IsCentered μ₁) (h₁s : HasCompactSupportMeasure μ₁)
    (hne : μ₀ ≠ μ₁) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    interactionEnergy (powerKernel α)
        (ENNReal.ofReal (1 - t) • μ₀ + ENNReal.ofReal t • μ₁) <
      ((1 - t : ℝ) : EReal) * interactionEnergy (powerKernel α) μ₀ +
        (t : EReal) * interactionEnergy (powerKernel α) μ₁ := by
  have hα_pos : 0 < α := by linarith [hα.1]
  rw [interactionEnergy_mix_eq (continuous_powerKernel hα_pos.le) (powerKernel_neg α) h₀s h₁s
      ht.1.le ht.2.le,
    interactionEnergy_powerKernel_eq hα_pos h₀s, interactionEnergy_powerKernel_eq hα_pos h₁s]
  have hquad_pos : 0 < (∫ z, powerKernel α (z.1 - z.2) ∂(μ₀.prod μ₀)) -
      2 * (∫ z, powerKernel α (z.1 - z.2) ∂(μ₀.prod μ₁)) +
      (∫ z, powerKernel α (z.1 - z.2) ∂(μ₁.prod μ₁)) := by
    simp only [powerKernel_apply, integral_div]
    rw [show (∫ z, ‖z.1 - z.2‖ ^ α ∂(μ₀.prod μ₀)) / α -
          2 * ((∫ z, ‖z.1 - z.2‖ ^ α ∂(μ₀.prod μ₁)) / α) +
          (∫ z, ‖z.1 - z.2‖ ^ α ∂(μ₁.prod μ₁)) / α =
        α⁻¹ * ((∫ z, ‖z.1 - z.2‖ ^ α ∂(μ₀.prod μ₀)) -
          2 * (∫ z, ‖z.1 - z.2‖ ^ α ∂(μ₀.prod μ₁)) +
          (∫ z, ‖z.1 - z.2‖ ^ α ∂(μ₁.prod μ₁))) by ring]
    rw [(lopes_formula (Or.inr hα) h₀c h₀s h₁c h₁s).2]
    exact mul_pos (inv_pos.mpr hα_pos)
      (mul_pos (lopesConstant_pos_of_Ioo hα)
        (lopes_fourier_integral_pos_of_ne (Or.inr hα) h₀c h₀s h₁c h₁s hne))
  have hrhs_eq : ((1 - t : ℝ) : EReal) *
        (((∫ z, ‖z.1 - z.2‖ ^ α ∂(μ₀.prod μ₀)) / (2 * α) : ℝ) : EReal) +
      (t : EReal) * (((∫ z, ‖z.1 - z.2‖ ^ α ∂(μ₁.prod μ₁)) / (2 * α) : ℝ) : EReal) =
      (((1 - t) * (∫ z, powerKernel α (z.1 - z.2) ∂(μ₀.prod μ₀)) / 2 +
        t * (∫ z, powerKernel α (z.1 - z.2) ∂(μ₁.prod μ₁)) / 2 : ℝ) : EReal) := by
    norm_cast
    simp only [powerKernel_apply, integral_div]
    ring
  rw [hrhs_eq, EReal.coe_lt_coe_iff]
  have hcoef : 0 < t * (1 - t) / 2 := div_pos (mul_pos ht.1 (sub_pos.mpr ht.2)) zero_lt_two
  nlinarith

/-- **case `0 < α < 2`.** On centered compactly
supported probability measures, `interactionEnergy (powerKernel α)` is strictly concave for
`0 < α < 2`. -/
theorem interactionEnergy_powerKernel_strictConcave {n : ℕ} [NeZero n] {α : ℝ}
    (hα : α ∈ Ioo 0 2) {μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin n))}
    (h₀c : IsCentered μ₀) (h₀s : HasCompactSupportMeasure μ₀)
    (h₁c : IsCentered μ₁) (h₁s : HasCompactSupportMeasure μ₁)
    (hne : μ₀ ≠ μ₁) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    ((1 - t : ℝ) : EReal) * interactionEnergy (powerKernel α) μ₀ +
        (t : EReal) * interactionEnergy (powerKernel α) μ₁ <
      interactionEnergy (powerKernel α)
        (ENNReal.ofReal (1 - t) • μ₀ + ENNReal.ofReal t • μ₁) := by
  have hα_pos : 0 < α := hα.1
  rw [interactionEnergy_mix_eq (continuous_powerKernel hα_pos.le) (powerKernel_neg α) h₀s h₁s
      ht.1.le ht.2.le,
    interactionEnergy_powerKernel_eq hα_pos h₀s, interactionEnergy_powerKernel_eq hα_pos h₁s]
  have hquad_neg : (∫ z, powerKernel α (z.1 - z.2) ∂(μ₀.prod μ₀)) -
      2 * (∫ z, powerKernel α (z.1 - z.2) ∂(μ₀.prod μ₁)) +
      (∫ z, powerKernel α (z.1 - z.2) ∂(μ₁.prod μ₁)) < 0 := by
    simp only [powerKernel_apply, integral_div]
    rw [show (∫ z, ‖z.1 - z.2‖ ^ α ∂(μ₀.prod μ₀)) / α -
          2 * ((∫ z, ‖z.1 - z.2‖ ^ α ∂(μ₀.prod μ₁)) / α) +
          (∫ z, ‖z.1 - z.2‖ ^ α ∂(μ₁.prod μ₁)) / α =
        α⁻¹ * ((∫ z, ‖z.1 - z.2‖ ^ α ∂(μ₀.prod μ₀)) -
          2 * (∫ z, ‖z.1 - z.2‖ ^ α ∂(μ₀.prod μ₁)) +
          (∫ z, ‖z.1 - z.2‖ ^ α ∂(μ₁.prod μ₁))) by ring]
    rw [(lopes_formula (Or.inl hα) h₀c h₀s h₁c h₁s).2]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr hα_pos)
      (mul_neg_of_neg_of_pos (lopesConstant_neg_of_Ioo hα)
        (lopes_fourier_integral_pos_of_ne (Or.inl hα) h₀c h₀s h₁c h₁s hne))
  have hlhs_eq : ((1 - t : ℝ) : EReal) *
        (((∫ z, ‖z.1 - z.2‖ ^ α ∂(μ₀.prod μ₀)) / (2 * α) : ℝ) : EReal) +
      (t : EReal) * (((∫ z, ‖z.1 - z.2‖ ^ α ∂(μ₁.prod μ₁)) / (2 * α) : ℝ) : EReal) =
      (((1 - t) * (∫ z, powerKernel α (z.1 - z.2) ∂(μ₀.prod μ₀)) / 2 +
        t * (∫ z, powerKernel α (z.1 - z.2) ∂(μ₁.prod μ₁)) / 2 : ℝ) : EReal) := by
    norm_cast
    simp only [powerKernel_apply, integral_div]
    ring
  rw [hlhs_eq, EReal.coe_lt_coe_iff]
  have hcoef : 0 < t * (1 - t) / 2 := div_pos (mul_pos ht.1 (sub_pos.mpr ht.2)) zero_lt_two
  nlinarith

/-- **`α = 2` formula.** For centered compactly
supported probability measures, `\mathcal{E}_{W_2}(\mu) = \frac{1}{2} \int \|x\|^2\,d\mu(x)`. -/
theorem interactionEnergy_powerKernel_two_eq {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμc : IsCentered μ) (hμs : HasCompactSupportMeasure μ) :
    interactionEnergy (powerKernel (n := n) 2) μ =
      (((1 / 2 : ℝ) * ∫ x, ‖x‖ ^ 2 ∂μ : ℝ) : EReal) := by
  rw [interactionEnergy_powerKernel_eq two_pos hμs]
  have h2 := integral_norm_sub_sq_prod_centered hμc hμs hμc hμs
  simp only [Real.rpow_two] at h2 ⊢
  rw [h2]
  congr 1
  ring

/-- **case `α = 2` affinity.** On centered compactly
supported probability measures, `interactionEnergy (powerKernel 2)` is affine on mixtures. -/
theorem interactionEnergy_powerKernel_two_affine {n : ℕ}
    {μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin n))}
    (h₀c : IsCentered μ₀) (h₀s : HasCompactSupportMeasure μ₀)
    (h₁c : IsCentered μ₁) (h₁s : HasCompactSupportMeasure μ₁)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    interactionEnergy (powerKernel (n := n) 2)
        (ENNReal.ofReal (1 - t) • μ₀ + ENNReal.ofReal t • μ₁) =
      ((1 - t : ℝ) : EReal) * interactionEnergy (powerKernel (n := n) 2) μ₀ +
        (t : EReal) * interactionEnergy (powerKernel (n := n) 2) μ₁ := by
  rw [interactionEnergy_mix_eq (continuous_powerKernel zero_le_two) (powerKernel_neg 2)
      h₀s h₁s ht0 ht1,
    interactionEnergy_powerKernel_eq two_pos h₀s, interactionEnergy_powerKernel_eq two_pos h₁s]
  have h00 := integral_norm_sub_sq_prod_centered h₀c h₀s h₀c h₀s
  have h01 := integral_norm_sub_sq_prod_centered h₀c h₀s h₁c h₁s
  have h11 := integral_norm_sub_sq_prod_centered h₁c h₁s h₁c h₁s
  have hquad0 : (∫ z, powerKernel 2 (z.1 - z.2) ∂(μ₀.prod μ₀)) -
      2 * (∫ z, powerKernel 2 (z.1 - z.2) ∂(μ₀.prod μ₁)) +
      (∫ z, powerKernel 2 (z.1 - z.2) ∂(μ₁.prod μ₁)) = 0 := by
    simp only [powerKernel_apply, integral_div, Real.rpow_two, h00, h01, h11]; ring
  rw [hquad0, mul_zero, sub_zero]
  simp only [powerKernel_apply, integral_div, Real.rpow_two]
  norm_cast
  ring

private lemma signed_prod_outer_self {n : ℕ} {μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin n))}
    (h₀s : HasCompactSupportMeasure μ₀) (h₁s : HasCompactSupportMeasure μ₁)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    (∫ z, u z.1 * u z.2 ∂(μ₀.prod μ₀)) - 2 * (∫ z, u z.1 * u z.2 ∂(μ₀.prod μ₁)) +
      (∫ z, u z.1 * u z.2 ∂(μ₁.prod μ₁)) =
      ((∫ x, u x ∂μ₀) - (∫ x, u x ∂μ₁)) ^ 2 := by
  have hsplit (σ₁ σ₂ : Measure (EuclideanSpace ℝ (Fin n)))
      (h₁ : HasCompactSupportMeasure σ₁) (h₂ : HasCompactSupportMeasure σ₂) :
      ∫ z, u z.1 * u z.2 ∂(σ₁.prod σ₂) = (∫ x, u x ∂σ₁) * (∫ y, u y ∂σ₂) := by
    have := h₁.isProbabilityMeasure
    have := h₂.isProbabilityMeasure
    exact integral_prod_mul (f := u) (g := u) (μ := σ₁) (ν := σ₂)
  rw [hsplit μ₀ μ₀ h₀s h₀s, hsplit μ₀ μ₁ h₀s h₁s, hsplit μ₁ μ₁ h₁s h₁s]
  ring

/-- **Direct fourth-power moment identity on centered compactly supported measures.** For
`ρ = μ₀ - μ₁` with `μ₀, μ₁ ∈ \mathcal{P}_0(\mathbb{R}^n) \cap \mathcal{P}_c(\mathbb{R}^n)`:
$$\iint \|x - y\|^4\,d\rho(x)\,d\rho(y)
  = 2\Bigl(\int \|x\|^2\,d\rho\Bigr)^2 + 4 \sum_{i,j} \Bigl(\int x_i x_j\,d\rho\Bigr)^2.$$ -/
theorem signedRpowFour_eq {n : ℕ} {μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin n))}
    (h₀c : IsCentered μ₀) (h₀s : HasCompactSupportMeasure μ₀)
    (h₁c : IsCentered μ₁) (h₁s : HasCompactSupportMeasure μ₁) :
    (∫ z, ‖z.1 - z.2‖ ^ 4 ∂(μ₀.prod μ₀)) - 2 * (∫ z, ‖z.1 - z.2‖ ^ 4 ∂(μ₀.prod μ₁)) +
        (∫ z, ‖z.1 - z.2‖ ^ 4 ∂(μ₁.prod μ₁)) =
      2 * ((∫ x, ‖x‖ ^ 2 ∂μ₀) - (∫ x, ‖x‖ ^ 2 ∂μ₁)) ^ 2 +
        4 * ∑ i : Fin n, ∑ j : Fin n,
          ((∫ x, x i * x j ∂μ₀) - (∫ x, x i * x j ∂μ₁)) ^ 2 := by
  have := h₀s.isProbabilityMeasure
  have := h₁s.isProbabilityMeasure
  have h4_expand (x y : EuclideanSpace ℝ (Fin n)) :
      ‖x - y‖ ^ 4 =
        ‖x‖ ^ 4 + ‖y‖ ^ 4 + 2 * (‖x‖ ^ 2 * ‖y‖ ^ 2) -
          4 * ∑ i : Fin n, (‖x‖ ^ 2 * x i) * y i -
          4 * ∑ i : Fin n, x i * (‖y‖ ^ 2 * y i) +
          4 * ∑ i : Fin n, ∑ j : Fin n, (x i * x j) * (y i * y j) := by
    have h2 : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x, y⟫ := by
      rw [norm_sub_sq_real]; ring
    have hinner : ⟪x, y⟫ = ∑ i : Fin n, x i * y i := by
      rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_; simp [mul_comm]
    have h4 : ‖x - y‖ ^ 4 = (‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x, y⟫) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, h2]
    have hsq : ⟪x, y⟫ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (x i * x j) * (y i * y j) := by
      rw [hinner, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_; ring
    have hxy1 : ‖x‖ ^ 2 * ⟪x, y⟫ = ∑ i : Fin n, (‖x‖ ^ 2 * x i) * y i := by
      rw [hinner, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    have hxy2 : ‖y‖ ^ 2 * ⟪x, y⟫ = ∑ i : Fin n, x i * (‖y‖ ^ 2 * y i) := by
      rw [hinner, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    calc ‖x - y‖ ^ 4 = (‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x, y⟫) ^ 2 := h4
      _ = ‖x‖ ^ 4 + ‖y‖ ^ 4 + 2 * (‖x‖ ^ 2 * ‖y‖ ^ 2) -
            4 * (‖x‖ ^ 2 * ⟪x, y⟫) - 4 * (‖y‖ ^ 2 * ⟪x, y⟫) + 4 * ⟪x, y⟫ ^ 2 := by ring
      _ = _ := by rw [hxy1, hxy2, hsq]
  have hprod_eval (σ₁ σ₂ : Measure (EuclideanSpace ℝ (Fin n)))
      (h₁ : HasCompactSupportMeasure σ₁) (h₂ : HasCompactSupportMeasure σ₂) :
      ∫ z, ‖z.1 - z.2‖ ^ 4 ∂(σ₁.prod σ₂) =
        (∫ z, ‖z.1‖ ^ 4 ∂(σ₁.prod σ₂)) +
        (∫ z, ‖z.2‖ ^ 4 ∂(σ₁.prod σ₂)) +
        2 * (∫ z, ‖z.1‖ ^ 2 * ‖z.2‖ ^ 2 ∂(σ₁.prod σ₂)) -
        4 * ∑ i : Fin n, (∫ z, (‖z.1‖ ^ 2 * z.1 i) * z.2 i ∂(σ₁.prod σ₂)) -
        4 * ∑ i : Fin n, (∫ z, z.1 i * (‖z.2‖ ^ 2 * z.2 i) ∂(σ₁.prod σ₂)) +
        4 * ∑ i : Fin n, ∑ j : Fin n, (∫ z, (z.1 i * z.1 j) * (z.2 i * z.2 j) ∂(σ₁.prod σ₂)) := by
    have hcp : ∀ {f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ},
        Continuous f → Integrable f (σ₁.prod σ₂) := fun hf ↦ integrable_continuous_prod h₁ h₂ hf
    have h1 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖z.1‖ ^ 4) (σ₁.prod σ₂) := hcp (by fun_prop)
    have h2 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ‖z.2‖ ^ 4) (σ₁.prod σ₂) := hcp (by fun_prop)
    have h3 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        2 * (‖z.1‖ ^ 2 * ‖z.2‖ ^ 2)) (σ₁.prod σ₂) := hcp (by fun_prop)
    have h4 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        4 * ∑ i : Fin n, (‖z.1‖ ^ 2 * z.1 i) * z.2 i) (σ₁.prod σ₂) :=
      (integrable_finsetSum _ fun i _ ↦ hcp (by fun_prop)).const_mul 4
    have h5 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        4 * ∑ i : Fin n, z.1 i * (‖z.2‖ ^ 2 * z.2 i)) (σ₁.prod σ₂) :=
      (integrable_finsetSum _ fun i _ ↦ hcp (by fun_prop)).const_mul 4
    have h6 : Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        4 * ∑ i : Fin n, ∑ j : Fin n, (z.1 i * z.1 j) * (z.2 i * z.2 j)) (σ₁.prod σ₂) :=
      (integrable_finsetSum _ fun i _ ↦
        integrable_finsetSum _ fun j _ ↦ hcp (by fun_prop)).const_mul 4
    have ha1 := integral_add h1 h2
    have ha2 := integral_add (h1.add h2) h3
    have hs1 := integral_sub ((h1.add h2).add h3) h4
    have hs2 := integral_sub (((h1.add h2).add h3).sub h4) h5
    have ha3 := integral_add ((((h1.add h2).add h3).sub h4).sub h5) h6
    dsimp only [Pi.add_apply, Pi.sub_apply] at ha1 ha2 hs1 hs2 ha3
    simp_rw [h4_expand]
    rw [ha3, hs2, hs1, ha2, ha1, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul,
      integral_finsetSum _ fun i _ ↦ hcp (by fun_prop),
      integral_finsetSum _ fun i _ ↦ hcp (by fun_prop),
      integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hcp (by fun_prop)]
    congr 1
    refine congrArg (4 * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
    exact integral_finsetSum _ fun j _ ↦ hcp (by fun_prop)
  have hcoord0 (σ : Measure (EuclideanSpace ℝ (Fin n))) (hc : IsCentered σ) (i : Fin n) :
      ∫ x, x i ∂σ = 0 := by
    have h1 : ∫ x, (EuclideanSpace.proj i) x ∂σ = (EuclideanSpace.proj i) (∫ x, x ∂σ) :=
      (EuclideanSpace.proj i).integral_comp_comm hc.integrable_id
    rw [hc.integral_eq_zero, map_zero] at h1
    exact h1
  have hfst4 (σ₁ σ₂ : Measure (EuclideanSpace ℝ (Fin n)))
      (h₁ : HasCompactSupportMeasure σ₁) (h₂ : HasCompactSupportMeasure σ₂) :
      ∫ z, ‖z.1‖ ^ 4 ∂(σ₁.prod σ₂) = ∫ x, ‖x‖ ^ 4 ∂σ₁ := by
    have := h₁.isProbabilityMeasure; have := h₂.isProbabilityMeasure
    rw [integral_prod _ (integrable_continuous_prod h₁ h₂ (by fun_prop))]; simp
  have hsnd4 (σ₁ σ₂ : Measure (EuclideanSpace ℝ (Fin n)))
      (h₁ : HasCompactSupportMeasure σ₁) (h₂ : HasCompactSupportMeasure σ₂) :
      ∫ z, ‖z.2‖ ^ 4 ∂(σ₁.prod σ₂) = ∫ y, ‖y‖ ^ 4 ∂σ₂ := by
    have := h₁.isProbabilityMeasure; have := h₂.isProbabilityMeasure
    rw [integral_prod_symm _ (integrable_continuous_prod h₁ h₂ (by fun_prop))]; simp
  have hcross1 (σ₁ σ₂ : Measure (EuclideanSpace ℝ (Fin n)))
      (h₁ : HasCompactSupportMeasure σ₁) (hc₂ : IsCentered σ₂) (h₂ : HasCompactSupportMeasure σ₂)
      (i : Fin n) :
      ∫ z, (‖z.1‖ ^ 2 * z.1 i) * z.2 i ∂(σ₁.prod σ₂) = 0 := by
    have := h₁.isProbabilityMeasure; have := h₂.isProbabilityMeasure
    rw [integral_prod_mul (f := fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2 * x i)
      (g := fun y : EuclideanSpace ℝ (Fin n) ↦ y i) (μ := σ₁) (ν := σ₂), hcoord0 σ₂ hc₂ i,
      mul_zero]
  have hcross2 (σ₁ σ₂ : Measure (EuclideanSpace ℝ (Fin n)))
      (hc₁ : IsCentered σ₁) (h₁ : HasCompactSupportMeasure σ₁) (h₂ : HasCompactSupportMeasure σ₂)
      (i : Fin n) :
      ∫ z, z.1 i * (‖z.2‖ ^ 2 * z.2 i) ∂(σ₁.prod σ₂) = 0 := by
    have := h₁.isProbabilityMeasure; have := h₂.isProbabilityMeasure
    rw [integral_prod_mul (f := fun x : EuclideanSpace ℝ (Fin n) ↦ x i)
      (g := fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2 * y i) (μ := σ₁) (ν := σ₂),
      hcoord0 σ₁ hc₁ i, zero_mul]
  rw [hprod_eval μ₀ μ₀ h₀s h₀s, hprod_eval μ₀ μ₁ h₀s h₁s, hprod_eval μ₁ μ₁ h₁s h₁s,
    hfst4 μ₀ μ₀ h₀s h₀s, hfst4 μ₀ μ₁ h₀s h₁s, hfst4 μ₁ μ₁ h₁s h₁s,
    hsnd4 μ₀ μ₀ h₀s h₀s, hsnd4 μ₀ μ₁ h₀s h₁s, hsnd4 μ₁ μ₁ h₁s h₁s]
  simp only [hcross1 μ₀ μ₀ h₀s h₀c h₀s, hcross1 μ₀ μ₁ h₀s h₁c h₁s, hcross1 μ₁ μ₁ h₁s h₁c h₁s,
    hcross2 μ₀ μ₀ h₀c h₀s h₀s, hcross2 μ₀ μ₁ h₀c h₀s h₁s, hcross2 μ₁ μ₁ h₁c h₁s h₁s,
    Finset.sum_const_zero, mul_zero, sub_zero]
  have t3 := signed_prod_outer_self h₀s h₁s (u := fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2)
  have t6 (i j : Fin n) :=
    signed_prod_outer_self h₀s h₁s (u := fun x : EuclideanSpace ℝ (Fin n) ↦ x i * x j)
  have hsum6 : (∑ i : Fin n, ∑ j : Fin n, ∫ z, (z.1 i * z.1 j) * (z.2 i * z.2 j) ∂(μ₀.prod μ₀)) -
      2 * (∑ i : Fin n, ∑ j : Fin n, ∫ z, (z.1 i * z.1 j) * (z.2 i * z.2 j) ∂(μ₀.prod μ₁)) +
      (∑ i : Fin n, ∑ j : Fin n, ∫ z, (z.1 i * z.1 j) * (z.2 i * z.2 j) ∂(μ₁.prod μ₁)) =
      ∑ i : Fin n, ∑ j : Fin n, ((∫ x, x i * x j ∂μ₀) - (∫ x, x i * x j ∂μ₁)) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ t6 i j
  linarith [t3, hsum6]

/-- **case `α = 4` convexity.** On centered
compactly supported probability measures, `interactionEnergy (powerKernel 4)` is convex. -/
theorem interactionEnergy_powerKernel_four_convex {n : ℕ}
    {μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin n))}
    (h₀c : IsCentered μ₀) (h₀s : HasCompactSupportMeasure μ₀)
    (h₁c : IsCentered μ₁) (h₁s : HasCompactSupportMeasure μ₁)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    interactionEnergy (powerKernel (n := n) 4)
        (ENNReal.ofReal (1 - t) • μ₀ + ENNReal.ofReal t • μ₁) ≤
      ((1 - t : ℝ) : EReal) * interactionEnergy (powerKernel (n := n) 4) μ₀ +
        (t : EReal) * interactionEnergy (powerKernel (n := n) 4) μ₁ := by
  rw [interactionEnergy_mix_eq (continuous_powerKernel (by norm_num)) (powerKernel_neg 4)
      h₀s h₁s ht0 ht1,
    interactionEnergy_powerKernel_eq (by norm_num) h₀s,
    interactionEnergy_powerKernel_eq (by norm_num) h₁s]
  have hquad_nonneg : 0 ≤ (∫ z, powerKernel 4 (z.1 - z.2) ∂(μ₀.prod μ₀)) -
      2 * (∫ z, powerKernel 4 (z.1 - z.2) ∂(μ₀.prod μ₁)) +
      (∫ z, powerKernel 4 (z.1 - z.2) ∂(μ₁.prod μ₁)) := by
    simp only [powerKernel_apply, integral_div]
    have hexp := signedRpowFour_eq h₀c h₀s h₁c h₁s
    have h4 : ∀ z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        ‖z.1 - z.2‖ ^ (4 : ℝ) = ‖z.1 - z.2‖ ^ (4 : ℕ) := fun z ↦ Real.rpow_natCast _ 4
    simp_rw [h4]
    rw [show (∫ z, ‖z.1 - z.2‖ ^ (4 : ℕ) ∂(μ₀.prod μ₀)) / 4 -
          2 * ((∫ z, ‖z.1 - z.2‖ ^ (4 : ℕ) ∂(μ₀.prod μ₁)) / 4) +
          (∫ z, ‖z.1 - z.2‖ ^ (4 : ℕ) ∂(μ₁.prod μ₁)) / 4 =
        (1 / 4 : ℝ) * ((∫ z, ‖z.1 - z.2‖ ^ (4 : ℕ) ∂(μ₀.prod μ₀)) -
          2 * (∫ z, ‖z.1 - z.2‖ ^ (4 : ℕ) ∂(μ₀.prod μ₁)) +
          (∫ z, ‖z.1 - z.2‖ ^ (4 : ℕ) ∂(μ₁.prod μ₁))) by ring, hexp]
    refine mul_nonneg (by norm_num) (add_nonneg (mul_nonneg zero_le_two (sq_nonneg _))
      (mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦
        Finset.sum_nonneg fun j _ ↦ sq_nonneg _)))
  have hrhs_eq : ((1 - t : ℝ) : EReal) *
        (((∫ z, ‖z.1 - z.2‖ ^ (4 : ℝ) ∂(μ₀.prod μ₀)) / (2 * 4) : ℝ) : EReal) +
      (t : EReal) * (((∫ z, ‖z.1 - z.2‖ ^ (4 : ℝ) ∂(μ₁.prod μ₁)) / (2 * 4) : ℝ) : EReal) =
      (((1 - t) * (∫ z, powerKernel 4 (z.1 - z.2) ∂(μ₀.prod μ₀)) / 2 +
        t * (∫ z, powerKernel 4 (z.1 - z.2) ∂(μ₁.prod μ₁)) / 2 : ℝ) : EReal) := by
    simp only [powerKernel_apply, integral_div]
    norm_cast
    ring
  rw [hrhs_eq, EReal.coe_le_coe_iff]
  have hcoef : 0 ≤ t * (1 - t) / 2 := div_nonneg (mul_nonneg ht0 (sub_nonneg.mpr ht1)) zero_le_two
  nlinarith

private lemma interactionEnergy_interactionKernel_eq_sub {n : ℕ} {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : HasCompactSupportMeasure μ) :
    interactionEnergy (interactionKernel α β) μ =
      interactionEnergy (powerKernel α) μ - interactionEnergy (powerKernel β) μ := by
  have hfa : Continuous (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      powerKernel α (z.1 - z.2)) :=
    (continuous_powerKernel hα).comp (continuous_fst.sub continuous_snd)
  have hfb : Continuous (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      powerKernel β (z.1 - z.2)) :=
    (continuous_powerKernel hβ).comp (continuous_fst.sub continuous_snd)
  have hfab : Continuous (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      interactionKernel α β (z.1 - z.2)) :=
    (continuous_interactionKernel hα hβ).comp (continuous_fst.sub continuous_snd)
  have hinta := integrable_continuous_prod hμ hμ hfa
  have hintb := integrable_continuous_prod hμ hμ hfb
  have hintab := integrable_continuous_prod hμ hμ hfab
  rw [interactionEnergy_of_integrable hintab, interactionEnergy_of_integrable hinta,
    interactionEnergy_of_integrable hintb]
  simp only [interactionKernel_apply]
  rw [integral_sub hinta hintb]
  norm_cast
  ring

private lemma interactionEnergy_powerKernel_convex_of_Icc {n : ℕ} [NeZero n] {α : ℝ}
    (hα2 : 2 ≤ α) (hα4 : α ≤ 4) {μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin n))}
    (h₀c : IsCentered μ₀) (h₀s : HasCompactSupportMeasure μ₀)
    (h₁c : IsCentered μ₁) (h₁s : HasCompactSupportMeasure μ₁)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    interactionEnergy (powerKernel α)
        (ENNReal.ofReal (1 - t) • μ₀ + ENNReal.ofReal t • μ₁) ≤
      ((1 - t : ℝ) : EReal) * interactionEnergy (powerKernel α) μ₀ +
        (t : EReal) * interactionEnergy (powerKernel α) μ₁ := by
  rcases hα2.eq_or_lt with rfl | h2lt
  · exact (interactionEnergy_powerKernel_two_affine h₀c h₀s h₁c h₁s ht0 ht1).le
  rcases hα4.eq_or_lt with rfl | hlt4
  · exact interactionEnergy_powerKernel_four_convex h₀c h₀s h₁c h₁s ht0 ht1
  rcases ht0.eq_or_lt with rfl | ht_pos
  · simp [sub_zero]
  rcases ht1.eq_or_lt with rfl | ht_lt1
  · simp [sub_self]
  by_cases hne : μ₀ = μ₁
  · subst hne
    have hsum : ENNReal.ofReal (1 - t) • μ₀ + ENNReal.ofReal t • μ₀ = μ₀ := by
      rw [← add_smul, ← ENNReal.ofReal_add (sub_nonneg.mpr ht1) ht0]
      norm_num
    rw [hsum, interactionEnergy_powerKernel_eq (by linarith) h₀s]
    norm_cast
    ring_nf
    exact le_rfl
  · exact (interactionEnergy_powerKernel_strictConvex ⟨h2lt, hlt4⟩ h₀c h₀s h₁c h₁s hne
      ⟨ht_pos, ht_lt1⟩).le

private lemma interactionEnergy_powerKernel_concave_of_Ioc {n : ℕ} [NeZero n] {β : ℝ}
    (hβ0 : 0 < β) (hβ2 : β ≤ 2) {μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin n))}
    (h₀c : IsCentered μ₀) (h₀s : HasCompactSupportMeasure μ₀)
    (h₁c : IsCentered μ₁) (h₁s : HasCompactSupportMeasure μ₁)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t : ℝ) : EReal) * interactionEnergy (powerKernel β) μ₀ +
        (t : EReal) * interactionEnergy (powerKernel β) μ₁ ≤
      interactionEnergy (powerKernel β)
        (ENNReal.ofReal (1 - t) • μ₀ + ENNReal.ofReal t • μ₁) := by
  rcases hβ2.eq_or_lt with rfl | hlt2
  · exact (interactionEnergy_powerKernel_two_affine h₀c h₀s h₁c h₁s ht0 ht1).ge
  rcases ht0.eq_or_lt with rfl | ht_pos
  · simp [sub_zero]
  rcases ht1.eq_or_lt with rfl | ht_lt1
  · simp [sub_self]
  by_cases hne : μ₀ = μ₁
  · subst hne
    have hsum : ENNReal.ofReal (1 - t) • μ₀ + ENNReal.ofReal t • μ₀ = μ₀ := by
      rw [← add_smul, ← ENNReal.ofReal_add (sub_nonneg.mpr ht1) ht0]
      norm_num
    rw [hsum, interactionEnergy_powerKernel_eq hβ0 h₀s]
    norm_cast
    ring_nf
    exact le_rfl
  · exact (interactionEnergy_powerKernel_strictConcave ⟨hβ0, hlt2⟩ h₀c h₀s h₁c h₁s hne
      ⟨ht_pos, ht_lt1⟩).le

/-- **combined strict convexity.** On centered
compactly supported probability measures, `interactionEnergy (interactionKernel α β)` is
strictly convex whenever `2 ≤ α ≤ 4`, `0 < β ≤ 2`, `(α, β) ≠ (4, 2)`, and `(α, β) ≠ (2, 2)`. -/
theorem interactionEnergy_interactionKernel_strictConvex {n : ℕ} [NeZero n] {α β : ℝ}
    (hα2 : 2 ≤ α) (hα4 : α ≤ 4) (hβ0 : 0 < β) (hβ2 : β ≤ 2)
    (hne42 : (α, β) ≠ (4, 2)) (hne22 : (α, β) ≠ (2, 2))
    {μ₀ μ₁ : Measure (EuclideanSpace ℝ (Fin n))}
    (h₀c : IsCentered μ₀) (h₀s : HasCompactSupportMeasure μ₀)
    (h₁c : IsCentered μ₁) (h₁s : HasCompactSupportMeasure μ₁)
    (hne : μ₀ ≠ μ₁) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    interactionEnergy (interactionKernel α β)
        (ENNReal.ofReal (1 - t) • μ₀ + ENNReal.ofReal t • μ₁) <
      ((1 - t : ℝ) : EReal) * interactionEnergy (interactionKernel α β) μ₀ +
        (t : EReal) * interactionEnergy (interactionKernel α β) μ₁ := by
  have hα0 : 0 ≤ α := by linarith
  have hmix_s := hasCompactSupportMeasure_mix h₀s h₁s ht.1.le ht.2.le
  rw [interactionEnergy_interactionKernel_eq_sub hα0 hβ0.le hmix_s,
    interactionEnergy_interactionKernel_eq_sub hα0 hβ0.le h₀s,
    interactionEnergy_interactionKernel_eq_sub hα0 hβ0.le h₁s]
  have hfa0 := interactionEnergy_powerKernel_eq (by linarith : 0 < α) h₀s
  have hfa1 := interactionEnergy_powerKernel_eq (by linarith : 0 < α) h₁s
  have hfb0 := interactionEnergy_powerKernel_eq hβ0 h₀s
  have hfb1 := interactionEnergy_powerKernel_eq hβ0 h₁s
  have hfam := interactionEnergy_powerKernel_eq (by linarith : 0 < α) hmix_s
  have hfbm := interactionEnergy_powerKernel_eq hβ0 hmix_s
  have hle_a := interactionEnergy_powerKernel_convex_of_Icc hα2 hα4 h₀c h₀s h₁c h₁s ht.1.le ht.2.le
  have hle_b := interactionEnergy_powerKernel_concave_of_Ioc hβ0 hβ2 h₀c h₀s h₁c h₁s ht.1.le ht.2.le
  have hstrict :
      interactionEnergy (powerKernel α) (ENNReal.ofReal (1 - t) • μ₀ + ENNReal.ofReal t • μ₁) -
        interactionEnergy (powerKernel β) (ENNReal.ofReal (1 - t) • μ₀ + ENNReal.ofReal t • μ₁) <
      (((1 - t : ℝ) : EReal) * interactionEnergy (powerKernel α) μ₀ +
          (t : EReal) * interactionEnergy (powerKernel α) μ₁) -
        (((1 - t : ℝ) : EReal) * interactionEnergy (powerKernel β) μ₀ +
          (t : EReal) * interactionEnergy (powerKernel β) μ₁) := by
    rcases hβ2.eq_or_lt with rfl | hβ_lt2
    · have hα_gt2 : 2 < α := lt_of_le_of_ne hα2 fun h ↦ hne22 (Prod.ext h.symm rfl)
      have hα_lt4 : α < 4 := lt_of_le_of_ne hα4 fun h ↦ hne42 (Prod.ext h rfl)
      have hlt_a := interactionEnergy_powerKernel_strictConvex ⟨hα_gt2, hα_lt4⟩
        h₀c h₀s h₁c h₁s hne ht
      rw [hfam, hfa0, hfa1] at hlt_a
      rw [hfbm, hfb0, hfb1] at hle_b
      rw [hfam, hfa0, hfa1, hfbm, hfb0, hfb1]
      norm_cast at hlt_a hle_b ⊢
      linarith
    · have hlt_b := interactionEnergy_powerKernel_strictConcave ⟨hβ0, hβ_lt2⟩
        h₀c h₀s h₁c h₁s hne ht
      rw [hfam, hfa0, hfa1] at hle_a
      rw [hfbm, hfb0, hfb1] at hlt_b
      rw [hfam, hfa0, hfa1, hfbm, hfb0, hfb1]
      norm_cast at hle_a hlt_b ⊢
      linarith
  refine hstrict.trans_eq ?_
  rw [hfa0, hfa1, hfb0, hfb1]
  norm_cast
  ring

end StrictConvexity

/-! ### Section 2: Corollary A.3 — Global uniqueness and `$d_\infty$`-local spherical symmetry -/

section RadialMinimizer

/-- **global uniqueness up to translation.** For `[NeZero n]`,
`2 ≤ α ≤ 4`, `0 < β ≤ 2` with `(α, β) ≠ (4, 2)` and `(α, β) ≠ (2, 2)`, any two compactly
supported global minimizers of `interactionEnergy (interactionKernel α β)` over
`{ρ | HasCompactSupportMeasure ρ}` are translates of one another. -/
theorem exists_eq_map_add_of_isGlobalMinimizer_interactionKernel {n : ℕ} [NeZero n] {α β : ℝ}
    (hα2 : 2 ≤ α) (hα4 : α ≤ 4) (hβ0 : 0 < β) (hβ2 : β ≤ 2)
    (hne42 : (α, β) ≠ (4, 2)) (hne22 : (α, β) ≠ (2, 2))
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsGlobalMinimizer (interactionKernel α β) {ρ | HasCompactSupportMeasure ρ} μ)
    (hν : IsGlobalMinimizer (interactionKernel α β) {ρ | HasCompactSupportMeasure ρ} ν) :
    ∃ a : EuclideanSpace ℝ (Fin n), ν = μ.map (· + a) := by
  have := hμ.mem.isProbabilityMeasure
  have := hν.mem.isProbabilityMeasure
  let mμ := ∫ y, y ∂μ
  let mν := ∫ y, y ∂ν
  let μ₀ := μ.map (· - mμ)
  let ν₀ := ν.map (· - mν)
  have hμ₀c : IsCentered μ₀ := hμ.mem.isCentered_map_sub_integral
  have hν₀c : IsCentered ν₀ := hν.mem.isCentered_map_sub_integral
  have hμ₀s : HasCompactSupportMeasure μ₀ := by
    simpa only [μ₀, sub_eq_add_neg] using hμ.mem.map_add (-mμ)
  have hν₀s : HasCompactSupportMeasure ν₀ := by
    simpa only [ν₀, sub_eq_add_neg] using hν.mem.map_add (-mν)
  have hEμ : interactionEnergy (interactionKernel α β) μ₀ =
      interactionEnergy (interactionKernel α β) μ :=
    interactionEnergy_map_sub_right (measurable_interactionKernel α β) μ mμ
  have hEν : interactionEnergy (interactionKernel α β) ν₀ =
      interactionEnergy (interactionKernel α β) ν :=
    interactionEnergy_map_sub_right (measurable_interactionKernel α β) ν mν
  have hEeq : interactionEnergy (interactionKernel α β) μ =
      interactionEnergy (interactionKernel α β) ν :=
    le_antisymm (hμ.le hν.mem) (hν.le hμ.mem)
  have hcenter_eq : μ₀ = ν₀ := by
    by_contra hne
    let mix := ENNReal.ofReal (1 - (1 / 2 : ℝ)) • μ₀ + ENNReal.ofReal (1 / 2 : ℝ) • ν₀
    have hmix_s : HasCompactSupportMeasure mix :=
      hasCompactSupportMeasure_mix hμ₀s hν₀s (by norm_num) (by norm_num)
    have hlt := interactionEnergy_interactionKernel_strictConvex hα2 hα4 hβ0 hβ2 hne42 hne22
      hμ₀c hμ₀s hν₀c hν₀s hne (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    have hle : interactionEnergy (interactionKernel α β) μ ≤
        interactionEnergy (interactionKernel α β) mix := hμ.le hmix_s
    have h0 : interactionEnergy (interactionKernel α β) μ₀ =
        (((∫ z, interactionKernel α β (z.1 - z.2) ∂(μ₀.prod μ₀)) / 2 : ℝ) : EReal) :=
      interactionEnergy_of_integrable (integrable_continuous_prod hμ₀s hμ₀s
        ((continuous_interactionKernel (by linarith) hβ0.le).comp
          (continuous_fst.sub continuous_snd)))
    rw [hEμ, hEν, ← hEeq, ← hEμ, h0] at hlt
    have hlt' : interactionEnergy (interactionKernel α β) mix <
        interactionEnergy (interactionKernel α β) μ := by
      refine hlt.trans_eq ?_
      rw [← hEμ, h0]
      norm_cast
      ring
    exact hlt'.not_ge hle
  refine ⟨mν - mμ, ?_⟩
  have hmap := congrArg (Measure.map (· + mν)) hcenter_eq
  dsimp only [μ₀, ν₀] at hmap
  rw [Measure.map_map (measurable_add_const mν) (measurable_sub_const mμ),
    Measure.map_map (measurable_add_const mν) (measurable_sub_const mν)] at hmap
  have hid : ((fun x : EuclideanSpace ℝ (Fin n) ↦ x + mν) ∘ fun x ↦ x - mν) = id := by
    ext x; simp [Function.comp_apply]
  have hcomp : ((fun x : EuclideanSpace ℝ (Fin n) ↦ x + mν) ∘ fun x ↦ x - mμ) =
      fun x ↦ x + (mν - mμ) := by
    ext x; simp only [Function.comp_apply, sub_add_eq_add_sub, add_sub_assoc]
  rw [hid, Measure.map_id, hcomp] at hmap
  exact hmap.symm

/-- **global uniqueness for probability minimizers with compact
support.** Any two compactly supported global minimizers over `{ρ | IsProbabilityMeasure ρ}`
are translates of one another. -/
theorem exists_eq_map_add_of_isGlobalMinimizer_prob_interactionKernel {n : ℕ} [NeZero n]
    {α β : ℝ} (hα2 : 2 ≤ α) (hα4 : α ≤ 4) (hβ0 : 0 < β) (hβ2 : β ≤ 2)
    (hne42 : (α, β) ≠ (4, 2)) (hne22 : (α, β) ≠ (2, 2))
    {μ ν : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsGlobalMinimizer (interactionKernel α β) {ρ | IsProbabilityMeasure ρ} μ)
    (hν : IsGlobalMinimizer (interactionKernel α β) {ρ | IsProbabilityMeasure ρ} ν) :
    ∃ a : EuclideanSpace ℝ (Fin n), ν = μ.map (· + a) := by
  have hβα : β < α := lt_of_le_of_ne (hβ2.trans hα2) fun h ↦
    hne22 (Prod.ext (le_antisymm (h ▸ hβ2) hα2) (le_antisymm hβ2 (h ▸ hα2)))
  have hμs : HasCompactSupportMeasure μ := hμ.hasCompactSupportMeasure hβ0 hβα
  have hνs : HasCompactSupportMeasure ν := hν.hasCompactSupportMeasure hβ0 hβα
  exact exists_eq_map_add_of_isGlobalMinimizer_interactionKernel hα2 hα4 hβ0 hβ2 hne42 hne22
    (hμ.mono (S' := {ρ | HasCompactSupportMeasure ρ}) (fun _ hc ↦ hc.isProbabilityMeasure) hμs)
    (hν.mono (S' := {ρ | HasCompactSupportMeasure ρ}) (fun _ hc ↦ hc.isProbabilityMeasure) hνs)

private lemma inner_u_rotVec {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) (huv : ⟪u, v⟫ = 0) (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪u, x + ((Real.cos θ - 1) * ⟪u, x⟫ - Real.sin θ * ⟪v, x⟫) • u +
        (Real.sin θ * ⟪u, x⟫ + (Real.cos θ - 1) * ⟪v, x⟫) • v⟫ =
      Real.cos θ * ⟪u, x⟫ - Real.sin θ * ⟪v, x⟫ := by
  simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one,
    huv, mul_zero, add_zero]
  ring

private lemma inner_v_rotVec {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)}
    (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪v, x + ((Real.cos θ - 1) * ⟪u, x⟫ - Real.sin θ * ⟪v, x⟫) • u +
        (Real.sin θ * ⟪u, x⟫ + (Real.cos θ - 1) * ⟪v, x⟫) • v⟫ =
      Real.sin θ * ⟪u, x⟫ + Real.cos θ * ⟪v, x⟫ := by
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm, huv]
  simp only [inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow, mul_one,
    hvu]
  ring

private lemma rotVec_comp {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) (θ₁ θ₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (x + ((Real.cos θ₂ - 1) * ⟪u, x⟫ - Real.sin θ₂ * ⟪v, x⟫) • u +
        (Real.sin θ₂ * ⟪u, x⟫ + (Real.cos θ₂ - 1) * ⟪v, x⟫) • v) +
      ((Real.cos θ₁ - 1) *
          ⟪u, x + ((Real.cos θ₂ - 1) * ⟪u, x⟫ - Real.sin θ₂ * ⟪v, x⟫) • u +
            (Real.sin θ₂ * ⟪u, x⟫ + (Real.cos θ₂ - 1) * ⟪v, x⟫) • v⟫ -
        Real.sin θ₁ *
          ⟪v, x + ((Real.cos θ₂ - 1) * ⟪u, x⟫ - Real.sin θ₂ * ⟪v, x⟫) • u +
            (Real.sin θ₂ * ⟪u, x⟫ + (Real.cos θ₂ - 1) * ⟪v, x⟫) • v⟫) • u +
      (Real.sin θ₁ *
          ⟪u, x + ((Real.cos θ₂ - 1) * ⟪u, x⟫ - Real.sin θ₂ * ⟪v, x⟫) • u +
            (Real.sin θ₂ * ⟪u, x⟫ + (Real.cos θ₂ - 1) * ⟪v, x⟫) • v⟫ +
        (Real.cos θ₁ - 1) *
          ⟪v, x + ((Real.cos θ₂ - 1) * ⟪u, x⟫ - Real.sin θ₂ * ⟪v, x⟫) • u +
            (Real.sin θ₂ * ⟪u, x⟫ + (Real.cos θ₂ - 1) * ⟪v, x⟫) • v⟫) • v =
      x + ((Real.cos (θ₁ + θ₂) - 1) * ⟪u, x⟫ - Real.sin (θ₁ + θ₂) * ⟪v, x⟫) • u +
        (Real.sin (θ₁ + θ₂) * ⟪u, x⟫ + (Real.cos (θ₁ + θ₂) - 1) * ⟪v, x⟫) • v := by
  rw [inner_u_rotVec hu huv, inner_v_rotVec hv huv, Real.cos_add, Real.sin_add]
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma norm_rotVec_eq {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖x + ((Real.cos θ - 1) * ⟪u, x⟫ - Real.sin θ * ⟪v, x⟫) • u +
        (Real.sin θ * ⟪u, x⟫ + (Real.cos θ - 1) * ⟪v, x⟫) • v‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
    ← real_inner_self_eq_norm_sq]
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm, huv]
  have hxu : ⟪x, u⟫ = ⟪u, x⟫ := real_inner_comm _ _
  have hxv : ⟪x, v⟫ = ⟪v, x⟫ := real_inner_comm _ _
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    real_inner_self_eq_norm_sq, hu, hv, one_pow, huv, hvu, hxu, hxv, RCLike.conj_to_real]
  have hcs := Real.cos_sq_add_sin_sq θ
  linear_combination (⟪u, x⟫ ^ 2 + ⟪v, x⟫ ^ 2) * hcs

/-- Two-dimensional planar rotation in the plane spanned by orthonormal vectors `u, v`, acting
as the identity on `{u, v}ᗮ`. -/
@[expose] def planarRot {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = 0) (θ : ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun x :=
    x + ((Real.cos θ - 1) * ⟪u, x⟫ - Real.sin θ * ⟪v, x⟫) • u +
      (Real.sin θ * ⟪u, x⟫ + (Real.cos θ - 1) * ⟪v, x⟫) • v
  invFun x :=
    x + ((Real.cos (-θ) - 1) * ⟪u, x⟫ - Real.sin (-θ) * ⟪v, x⟫) • u +
      (Real.sin (-θ) * ⟪u, x⟫ + (Real.cos (-θ) - 1) * ⟪v, x⟫) • v
  left_inv x := by dsimp only; rw [rotVec_comp hu hv huv (-θ) θ x, neg_add_cancel]; simp
  right_inv x := by dsimp only; rw [rotVec_comp hu hv huv θ (-θ) x, add_neg_cancel]; simp
  map_add' x y := by simp only [inner_add_right]; module
  map_smul' c x := by simp only [inner_smul_right, RingHom.id_apply]; module
  norm_map' x := by exact norm_rotVec_eq hu hv huv θ x

/-- Evaluation of a 2D planar rotation `planarRot hu hv huv θ` at `x`. -/
@[simp, grind =]
theorem planarRot_apply {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = 0) (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    planarRot hu hv huv θ x =
      x + ((Real.cos θ - 1) * ⟪u, x⟫ - Real.sin θ * ⟪v, x⟫) • u +
        (Real.sin θ * ⟪u, x⟫ + (Real.cos θ - 1) * ⟪v, x⟫) • v :=
  rfl

/-- Inverse of `planarRot hu hv huv θ` is the planar rotation by `-θ`. -/
@[simp]
theorem planarRot_symm {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = 0) (θ : ℝ) :
    (planarRot hu hv huv θ).symm = planarRot hu hv huv (-θ) :=
  LinearIsometryEquiv.ext fun _ ↦ rfl

/-- Zero-angle planar rotation `planarRot hu hv huv 0` is the identity isometry. -/
@[simp]
theorem planarRot_zero {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = 0) :
    planarRot hu hv huv 0 = LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)) := by
  ext x; simp [planarRot_apply]

/-- Composition of two coplanar rotations adds their angles. -/
theorem planarRot_add {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : ⟪u, v⟫ = 0) (θ₁ θ₂ : ℝ) :
    planarRot hu hv huv (θ₁ + θ₂) =
      (planarRot hu hv huv θ₂).trans (planarRot hu hv huv θ₁) := by
  refine LinearIsometryEquiv.ext fun x ↦ ?_
  dsimp only [LinearIsometryEquiv.trans_apply, planarRot_apply]
  exact (rotVec_comp hu hv huv θ₁ θ₂ x).symm

/-- Displacement bound `‖planarRot hu hv huv θ x - x‖ ≤ |θ| * ‖x‖`. -/
theorem norm_planarRot_sub_self_le {n : ℕ} {u v : EuclideanSpace ℝ (Fin n)}
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0) (θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ‖planarRot hu hv huv θ x - x‖ ≤ |θ| * ‖x‖ := by
  have hvu : ⟪v, u⟫ = 0 := by rw [real_inner_comm, huv]
  have hsub : planarRot hu hv huv θ x - x =
      ((Real.cos θ - 1) * ⟪u, x⟫ - Real.sin θ * ⟪v, x⟫) • u +
        (Real.sin θ * ⟪u, x⟫ + (Real.cos θ - 1) * ⟪v, x⟫) • v := by
    rw [planarRot_apply]; abel
  have hnorm_sq : ‖planarRot hu hv huv θ x - x‖ ^ 2 =
      ((Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2) * (⟪u, x⟫ ^ 2 + ⟪v, x⟫ ^ 2) := by
    rw [hsub, ← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, hu, hv, one_pow, huv, hvu, RCLike.conj_to_real]
    ring
  have htrig : (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 ≤ θ ^ 2 := by
    have hid : (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
      have h1 : Real.cos θ = Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 := by
        simpa [two_mul, add_halves] using Real.cos_two_mul' (θ / 2)
      have h2 : Real.cos (θ / 2) ^ 2 + Real.sin (θ / 2) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ / 2)
      have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
      nlinarith
    have hsin : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 := by
      rw [← sq_abs (Real.sin (θ / 2)), ← sq_abs (θ / 2)]
      exact pow_le_pow_left₀ (abs_nonneg _) (Real.abs_sin_le_abs) 2
    rw [hid]; nlinarith
  have hbessel : ⟪u, x⟫ ^ 2 + ⟪v, x⟫ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h0 : 0 ≤ ‖x - ⟪u, x⟫ • u - ⟪v, x⟫ • v‖ ^ 2 := sq_nonneg _
    rw [← real_inner_self_eq_norm_sq] at h0
    have hxu : ⟪x, u⟫ = ⟪u, x⟫ := real_inner_comm _ _
    have hxv : ⟪x, v⟫ = ⟪v, x⟫ := real_inner_comm _ _
    simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, hu, hv, one_pow, huv, hvu, hxu, hxv,
      RCLike.conj_to_real] at h0
    linarith
  have hsq : ‖planarRot hu hv huv θ x - x‖ ^ 2 ≤ (|θ| * ‖x‖) ^ 2 := by
    rw [hnorm_sq, mul_pow, sq_abs]
    exact mul_le_mul htrig hbessel (by positivity) (sq_nonneg θ)
  exact le_of_sq_le_sq hsq (mul_nonneg (abs_nonneg θ) (norm_nonneg x))

private lemma exists_unit_orth_of_two_le {n : ℕ} (hn : 2 ≤ n)
    (u : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) :
    ∃ v : EuclideanSpace ℝ (Fin n), ‖v‖ = 1 ∧ ⟪u, v⟫ = 0 := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i0 (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i1 (1 : ℝ)
  have he0 : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
  have he1 : ‖e1‖ = 1 := by simp [e1, PiLp.norm_single]
  let w0 : EuclideanSpace ℝ (Fin n) := e0 - ⟪u, e0⟫ • u
  let w1 : EuclideanSpace ℝ (Fin n) := e1 - ⟪u, e1⟫ • u
  have hw0_orth : ⟪u, w0⟫ = 0 := by simp [w0, inner_sub_right, inner_smul_right, hu]
  have hw1_orth : ⟪u, w1⟫ = 0 := by simp [w1, inner_sub_right, inner_smul_right, hu]
  have hw0_sq : ‖w0‖ ^ 2 = 1 - ⟪u, e0⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [w0, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, he0, hu, one_pow, real_inner_comm e0 u]
    ring
  have hw1_sq : ‖w1‖ ^ 2 = 1 - ⟪u, e1⟫ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [w1, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, he1, hu, one_pow, real_inner_comm e1 u]
    ring
  have hsum_le : ⟪u, e0⟫ ^ 2 + ⟪u, e1⟫ ^ 2 ≤ 1 := by
    have hiu0 : ⟪u, e0⟫ = u i0 := by simp [e0, EuclideanSpace.inner_single_right]
    have hiu1 : ⟪u, e1⟫ = u i1 := by simp [e1, EuclideanSpace.inner_single_right]
    rw [hiu0, hiu1]
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {i0, i1})
      fun i _ _ ↦ sq_nonneg (u i)
    rw [Finset.sum_pair hne, ← EuclideanSpace.real_norm_sq_eq, hu, one_pow] at hle
    exact hle
  have hw_pos : 0 < ‖w0‖ ^ 2 + ‖w1‖ ^ 2 := by linarith [hw0_sq, hw1_sq, hsum_le]
  have hw_ne : w0 ≠ 0 ∨ w1 ≠ 0 := by
    by_contra hboth; push Not at hboth
    rw [hboth.1, hboth.2, norm_zero, zero_pow two_ne_zero, add_zero] at hw_pos
    exact lt_irrefl 0 hw_pos
  rcases hw_ne with hw0 | hw1
  · refine ⟨‖w0‖⁻¹ • w0, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]
    · rw [inner_smul_right, hw0_orth, mul_zero]
  · refine ⟨‖w1‖⁻¹ • w1, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw1)]
    · rw [inner_smul_right, hw1_orth, mul_zero]

private lemma exists_planarRot_map_eq_of_norm_eq {n : ℕ} (hn : 2 ≤ n)
    {x y : EuclideanSpace ℝ (Fin n)} (hnorm : ‖x‖ = ‖y‖) :
    ∃ (u v : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (huv : ⟪u, v⟫ = 0)
      (θ : ℝ), planarRot hu hv huv θ x = y := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i0 (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i1 (1 : ℝ)
  have he0 : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
  have he1 : ‖e1‖ = 1 := by simp [e1, PiLp.norm_single]
  have he01 : ⟪e0, e1⟫ = 0 := by simp [e0, e1, EuclideanSpace.inner_single_right, hne.symm]
  by_cases hx0 : x = 0
  · subst hx0
    have hy0 : y = 0 := norm_eq_zero.mp (by simpa using hnorm.symm)
    subst hy0
    exact ⟨e0, e1, he0, he1, he01, 0, by simp⟩
  set c : ℝ := ‖x‖
  have hc : 0 < c := norm_pos_iff.mpr hx0
  let u : EuclideanSpace ℝ (Fin n) := c⁻¹ • x
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le), inv_mul_cancel₀ hc.ne']
  have hcu : c • u = x := by dsimp [u]; rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
  let a : ℝ := ⟪u, y⟫
  let w : EuclideanSpace ℝ (Fin n) := y - a • u
  have huw : ⟪u, w⟫ = 0 := by simp [w, a, inner_sub_right, inner_smul_right, hu]
  have hpyth : a ^ 2 + ‖w‖ ^ 2 = c ^ 2 := by
    have hyw : y = a • u + w := by simp [w]
    have hnorm_y : ⟪a • u + w, a • u + w⟫ = c ^ 2 := by
      rw [← hyw, real_inner_self_eq_norm_sq, ← hnorm]
    have hwu : ⟪w, u⟫ = 0 := by rw [real_inner_comm, huw]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
      real_inner_self_eq_norm_sq, hu, one_pow, huw, hwu, RCLike.conj_to_real, mul_zero,
      zero_add] at hnorm_y
    linarith
  by_cases hw0 : w = 0
  · obtain ⟨v, hv, huv⟩ := exists_unit_orth_of_two_le hn u hu
    have hw_sq0 : ‖w‖ ^ 2 = 0 := by simp [hw0]
    rw [hw_sq0, add_zero] at hpyth
    have ha_cases : a = c ∨ a = -c := sq_eq_sq_iff_eq_or_eq_neg.mp hpyth
    have hy_eq : y = a • u := sub_eq_zero.mp hw0
    rcases ha_cases with ha | ha
    · refine ⟨u, v, hu, hv, huv, 0, ?_⟩; simp [hy_eq, hcu, ha]
    · refine ⟨u, v, hu, hv, huv, Real.pi, ?_⟩
      have huc : ⟪u, c • u⟫ = c := by
        rw [inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
      have hvc : ⟪v, c • u⟫ = 0 := by
        rw [inner_smul_right, real_inner_comm, huv, mul_zero]
      rw [← hcu, planarRot_apply, huc, hvc]
      simp only [Real.cos_pi, Real.sin_pi, hy_eq, ha]
      module
  · set b : ℝ := ‖w‖
    have hb : 0 < b := norm_pos_iff.mpr hw0
    let v : EuclideanSpace ℝ (Fin n) := b⁻¹ • w
    have hv : ‖v‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hb.le), inv_mul_cancel₀ hb.ne']
    have huv : ⟪u, v⟫ = 0 := by rw [inner_smul_right, huw, mul_zero]
    have hbv : b • v = w := by dsimp [v]; rw [smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
    have hy_eq : y = a • u + b • v := by rw [hbv]; simp [w]
    have ha_sq : a ^ 2 ≤ c ^ 2 := by linarith [sq_nonneg ‖w‖]
    have hle1 : -1 ≤ a / c := by
      rw [le_div_iff₀ hc, neg_one_mul]; nlinarith [abs_le_of_sq_le_sq' ha_sq hc.le]
    have hle2 : a / c ≤ 1 := by
      rw [div_le_one hc]; nlinarith [abs_le_of_sq_le_sq' ha_sq hc.le]
    let θ := Real.arccos (a / c)
    have hcos : Real.cos θ = a / c := Real.cos_arccos hle1 hle2
    have hsin : Real.sin θ = b / c := by
      rw [Real.sin_arccos]
      have hsq : 1 - (a / c) ^ 2 = (b / c) ^ 2 := by field_simp [hc.ne']; linarith
      rw [hsq, Real.sqrt_sq (div_nonneg hb.le hc.le)]
    refine ⟨u, v, hu, hv, huv, θ, ?_⟩
    have huc : ⟪u, c • u⟫ = c := by
      rw [inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow, mul_one]
    have hvc : ⟪v, c • u⟫ = 0 := by
      rw [inner_smul_right, real_inner_comm, huv, mul_zero]
    rw [← hcu, planarRot_apply, huc, hvc, hcos, hsin, hy_eq]
    have hca : c * (a / c) = a := mul_div_cancel₀ a hc.ne'
    have hcb : c * (b / c) = b := mul_div_cancel₀ b hc.ne'
    simp only [mul_zero, sub_zero, add_zero]
    rw [show c • u + ((a / c - 1) * c) • u + (b / c * c) • v =
        (c * (a / c)) • u + (c * (b / c)) • v by module, hca, hcb]

/-- **Planar rotation invariance implies full $O(n)$ spherical symmetry** in dimension `n ≥ 2`,
via radial invariance of the characteristic function and `Measure.ext_of_charFun`. -/
theorem isSphericallySymmetric_of_forall_planarRot {n : ℕ} (hn : 2 ≤ n)
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsFiniteMeasure μ]
    (hrot : ∀ (u v : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
      (huv : ⟪u, v⟫ = 0) (θ : ℝ), μ.map (planarRot hu hv huv θ) = μ) :
    IsSphericallySymmetric μ := by
  have hchar_rad : ∀ ξ₁ ξ₂ : EuclideanSpace ℝ (Fin n),
      ‖ξ₁‖ = ‖ξ₂‖ → charFun μ ξ₁ = charFun μ ξ₂ := by
    intro ξ₁ ξ₂ hnorm
    obtain ⟨u, v, hu, hv, huv, θ, hmap⟩ := exists_planarRot_map_eq_of_norm_eq hn hnorm
    have hinv := hrot u v hu hv huv (-θ)
    conv_lhs => rw [← hinv]
    rw [charFun_apply, charFun_apply,
      integral_map (planarRot hu hv huv (-θ)).continuous.measurable.aemeasurable (by fun_prop)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    have hinner : ⟪planarRot hu hv huv (-θ) x, ξ₁⟫ = ⟪x, ξ₂⟫ := by
      rw [← (planarRot hu hv huv θ).inner_map_map, hmap]
      have hcancel : planarRot hu hv huv θ (planarRot hu hv huv (-θ) x) = x := by
        rw [← LinearIsometryEquiv.trans_apply, ← planarRot_add, add_neg_cancel, planarRot_zero]
        rfl
      rw [hcancel]
    rw [hinner]
  rw [isSphericallySymmetric_iff]
  intro U
  refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
  rw [charFun_apply, charFun_apply,
    integral_map U.continuous.measurable.aemeasurable (by fun_prop)]
  have heq_int : (∫ x, Complex.exp (⟪U x, ξ⟫ * Complex.I) ∂μ) =
      charFun μ (U.symm ξ) := by
    rw [charFun_apply]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    nth_rewrite 1 [← U.apply_symm_apply ξ]
    rw [U.inner_map_map]
  rw [heq_int]
  exact hchar_rad (U.symm ξ) ξ (U.symm.norm_map ξ)

/-- **`$d_\infty$`-local spherical symmetry.** For `n ≥ 2`,
`2 ≤ α ≤ 4`, `0 < β ≤ 2` with `(α, β) ≠ (4, 2)` and `(α, β) ≠ (2, 2)`, every `$d_\infty$`-local
minimizer of `interactionEnergy (interactionKernel α β)` over compactly supported probability
measures has a spherically symmetric centered translate. -/
theorem isSphericallySymmetric_centered_of_isWInftyLocalMinimizer {n : ℕ} (hn : 2 ≤ n)
    {α β : ℝ} (hα2 : 2 ≤ α) (hα4 : α ≤ 4) (hβ0 : 0 < β) (hβ2 : β ≤ 2)
    (hne42 : (α, β) ≠ (4, 2)) (hne22 : (α, β) ≠ (2, 2))
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hμ : IsWInftyLocalMinimizer (interactionKernel α β) {ρ | HasCompactSupportMeasure ρ} μ) :
    IsSphericallySymmetric (μ.map (fun x ↦ x - ∫ y, y ∂μ)) := by
  have : NeZero n := ⟨by omega⟩
  have := hμ.mem.isProbabilityMeasure
  let m : EuclideanSpace ℝ (Fin n) := ∫ y, y ∂μ
  let μ₀ : Measure (EuclideanSpace ℝ (Fin n)) := μ.map (fun x ↦ x - m)
  have hμ₀c : IsCentered μ₀ := hμ.mem.isCentered_map_sub_integral
  have hμ₀s : HasCompactSupportMeasure μ₀ := by
    simpa only [μ₀, sub_eq_add_neg] using hμ.mem.map_add (-m)
  have := hμ₀s.isProbabilityMeasure
  obtain ⟨_, r, hr, hmin⟩ := isWInftyLocalMinimizer_iff_exists_pos_real.mp hμ
  have hmin₀ : ∀ ρ : Measure (EuclideanSpace ℝ (Fin n)),
      HasCompactSupportMeasure ρ →
      TauCeti.wassersteinEDist ⊤ μ₀ ρ < ENNReal.ofReal r →
      interactionEnergy (interactionKernel α β) μ₀ ≤
        interactionEnergy (interactionKernel α β) ρ := by
    intro ρ hρs hd
    have := hρs.isProbabilityMeasure
    let ρ' : Measure (EuclideanSpace ℝ (Fin n)) := ρ.map (· + m)
    have hρ's : HasCompactSupportMeasure ρ' := hρs.map_add m
    have hmap_back : ρ'.map (fun x ↦ x - m) = ρ := by
      rw [Measure.map_map (measurable_sub_const m) (measurable_add_const m)]
      have hid : ((fun x : EuclideanSpace ℝ (Fin n) ↦ x - m) ∘ fun x ↦ x + m) = id := by
        ext x; simp [Function.comp_apply]
      rw [hid, Measure.map_id]
    have hiso : Isometry (fun x : EuclideanSpace ℝ (Fin n) ↦ x - m) :=
      Isometry.of_dist_eq fun x y ↦ by simp [dist_eq_norm]
    have hemb : MeasurableEmbedding (fun x : EuclideanSpace ℝ (Fin n) ↦ x - m) :=
      (Homeomorph.subRight m).measurableEmbedding
    have hd' : TauCeti.wassersteinEDist ⊤ μ ρ' < ENNReal.ofReal r := by
      rwa [← TauCeti.wassersteinEDist_map_eq (p := ⊤) hemb hiso μ ρ', hmap_back]
    have hle := hmin ρ' hρ's hd'
    rw [interactionEnergy_map_sub_right (measurable_interactionKernel α β) μ m,
      ← interactionEnergy_map_add_right (measurable_interactionKernel α β) ρ m]
    exact hle
  obtain ⟨R, hR, hsupp⟩ := hμ₀s.exists_support_subset_closedBall
  have hsmall_rot : ∀ (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)),
      (∀ x ∈ μ₀.support, ‖U x - x‖ ≤ r / 2) → μ₀.map U = μ₀ := by
    intro U hU
    by_contra hne
    let ν : Measure (EuclideanSpace ℝ (Fin n)) := μ₀.map U
    have hνc : IsCentered ν := hμ₀c.map_linearIsometryEquiv U
    have hνs : HasCompactSupportMeasure ν := hμ₀s.map_linearIsometryEquiv U
    let mix : Measure (EuclideanSpace ℝ (Fin n)) :=
      ENNReal.ofReal (1 - (1 / 2 : ℝ)) • μ₀ + ENNReal.ofReal (1 / 2 : ℝ) • ν
    have hmix_s : HasCompactSupportMeasure mix :=
      hasCompactSupportMeasure_mix hμ₀s hνs (by norm_num) (by norm_num)
    let c : ℝ≥0∞ := ENNReal.ofReal (1 / 2 : ℝ)
    let f₁ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
      fun x ↦ (x, x)
    let f₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
      fun x ↦ (x, U x)
    let π : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
      c • μ₀.map f₁ + c • μ₀.map f₂
    have hf₁_m : Measurable f₁ := measurable_id.prodMk measurable_id
    have hf₂_m : Measurable f₂ := measurable_id.prodMk U.continuous.measurable
    have hπ : TauCeti.IsCoupling π μ₀ mix := by
      refine ⟨?_, ?_⟩
      · rw [Measure.fst, Measure.map_add _ _ measurable_fst,
          Measure.map_smul _ measurable_fst.aemeasurable,
          Measure.map_smul _ measurable_fst.aemeasurable,
          Measure.map_map measurable_fst hf₁_m, Measure.map_map measurable_fst hf₂_m]
        simp only [f₁, f₂, Function.comp_def]
        change c • μ₀.map id + c • μ₀.map id = μ₀
        rw [Measure.map_id, ← add_smul, show c + c = 1 by
          dsimp [c]; rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num, one_smul]
      · rw [Measure.snd, Measure.map_add _ _ measurable_snd,
          Measure.map_smul _ measurable_snd.aemeasurable,
          Measure.map_smul _ measurable_snd.aemeasurable,
          Measure.map_map measurable_snd hf₁_m, Measure.map_map measurable_snd hf₂_m]
        simp only [f₁, f₂, Function.comp_def]
        change c • μ₀.map id + c • μ₀.map U = mix
        rw [Measure.map_id]
        simp only [mix, ν, c]
        norm_num
    have hd_le : TauCeti.wassersteinEDist ⊤ μ₀ mix ≤ ENNReal.ofReal (r / 2) := by
      refine (TauCeti.wassersteinEDist_le hπ ⊤).trans ?_
      rw [eLpNorm_exponent_top measurable_edist.aestronglyMeasurable]
      refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
      have hae₁ : ∀ᵐ z ∂(μ₀.map f₁), edist z.1 z.2 ≤ ENNReal.ofReal (r / 2) := by
        rw [ae_map_iff hf₁_m.aemeasurable (measurableSet_le measurable_edist measurable_const)]
        filter_upwards [hμ₀s.ae_mem_support] with x _
        simp [f₁]
      have hae₂ : ∀ᵐ z ∂(μ₀.map f₂), edist z.1 z.2 ≤ ENNReal.ofReal (r / 2) := by
        rw [ae_map_iff hf₂_m.aemeasurable (measurableSet_le measurable_edist measurable_const)]
        filter_upwards [hμ₀s.ae_mem_support] with x hx
        simpa [f₂, edist_dist, dist_eq_norm, norm_sub_rev] using
          ENNReal.ofReal_le_ofReal (hU x hx)
      have hae : ∀ᵐ z ∂π, edist z.1 z.2 ≤ ENNReal.ofReal (r / 2) := by
        dsimp [π]
        rw [ae_add_measure_iff]
        exact ⟨Measure.ae_smul_measure hae₁ c, Measure.ae_smul_measure hae₂ c⟩
      filter_upwards [hae] with z hz
      simpa only [eNorm_eq_self] using hz
    have hd_lt : TauCeti.wassersteinEDist ⊤ μ₀ mix < ENNReal.ofReal r :=
      hd_le.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hr).mpr (half_lt_self hr))
    have hle := hmin₀ mix hmix_s hd_lt
    have hlt := interactionEnergy_interactionKernel_strictConvex hα2 hα4 hβ0 hβ2 hne42 hne22
      hμ₀c hμ₀s hνc hνs (Ne.symm hne) (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    have hEν : interactionEnergy (interactionKernel α β) ν =
        interactionEnergy (interactionKernel α β) μ₀ :=
      interactionEnergy_interactionKernel_map_linearIsometryEquiv α β U μ₀
    have h0 : interactionEnergy (interactionKernel α β) μ₀ =
        (((∫ z, interactionKernel α β (z.1 - z.2) ∂(μ₀.prod μ₀)) / 2 : ℝ) : EReal) :=
      interactionEnergy_of_integrable (integrable_continuous_prod hμ₀s hμ₀s
        ((continuous_interactionKernel (by linarith) hβ0.le).comp
          (continuous_fst.sub continuous_snd)))
    rw [hEν, h0] at hlt
    have hlt' : interactionEnergy (interactionKernel α β) mix <
        interactionEnergy (interactionKernel α β) μ₀ := by
      refine hlt.trans_eq ?_
      rw [h0]; norm_cast; ring
    exact hlt'.not_ge hle
  refine isSphericallySymmetric_of_forall_planarRot hn fun u v hu hv huv θ ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * |θ| * R / r)
  let m' : ℕ := max 1 k
  have hm'_pos : (0 : ℝ) < m' := by
    have : 1 ≤ m' := le_max_left 1 k
    exact_mod_cast (by omega : 0 < m')
  have hm'_ge : 2 * |θ| * R / r ≤ m' :=
    (le_of_lt hk).trans (by exact_mod_cast le_max_right 1 k)
  let δ : ℝ := θ / m'
  have hstep : μ₀.map (planarRot hu hv huv δ) = μ₀ := by
    refine hsmall_rot (planarRot hu hv huv δ) fun x hx ↦ ?_
    have hxR : ‖x‖ ≤ R := mem_closedBall_zero_iff.mp (hsupp hx)
    calc ‖planarRot hu hv huv δ x - x‖
        ≤ |δ| * ‖x‖ := norm_planarRot_sub_self_le hu hv huv δ x
      _ ≤ (|θ| / m') * R := by
          rw [show |δ| = |θ| / m' by rw [abs_div, abs_of_pos hm'_pos]]
          exact mul_le_mul_of_nonneg_right le_rfl (norm_nonneg x) |>.trans
            (mul_le_mul_of_nonneg_left hxR (div_nonneg (abs_nonneg θ) hm'_pos.le))
      _ ≤ r / 2 := by
          rw [div_mul_eq_mul_div, div_le_div_iff₀ hm'_pos zero_lt_two]
          have hmul := (div_le_iff₀ hr).mp hm'_ge
          nlinarith
  have hind : ∀ j : ℕ, μ₀.map (planarRot hu hv huv ((j : ℝ) * δ)) = μ₀ := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.cast_succ, add_mul, one_mul, planarRot_add]
      change μ₀.map (⇑(planarRot hu hv huv (j * δ)) ∘ ⇑(planarRot hu hv huv δ)) = μ₀
      rw [← Measure.map_map (planarRot hu hv huv ((j : ℝ) * δ)).continuous.measurable
        (planarRot hu hv huv δ).continuous.measurable, hstep, ih]
  simpa [δ, mul_div_cancel₀ θ hm'_pos.ne'] using hind m'

end RadialMinimizer

/-! ### Section 3: `[Nontrivial]` Witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Non-vanishing witness for `signedFourierDiff` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_signedFourierDiff_ne_zero_fin_two :
    ∃ μ ν : Measure (EuclideanSpace ℝ (Fin 2)),
      IsCentered μ ∧ HasCompactSupportMeasure μ ∧ IsCentered ν ∧ HasCompactSupportMeasure ν ∧
        signedFourierDiff μ ν ((1 / 2 : ℝ) • EuclideanSpace.single 0 1) ≠ 0 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
    ENNReal.ofReal (1 / 2) • Measure.dirac (-e₀) + ENNReal.ofReal (1 / 2) • Measure.dirac e₀
  let ν : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac (0 : EuclideanSpace ℝ (Fin 2))
  have hprob_μ : IsProbabilityMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  have hμs : HasCompactSupportMeasure μ := by
    rw [hasCompactSupportMeasure_iff_exists_isCompact]
    refine ⟨hprob_μ, {-e₀, e₀}, ({-e₀, e₀} : Set (EuclideanSpace ℝ (Fin 2))).toFinite.isCompact, ?_⟩
    have hclosed : IsClosed ({-e₀, e₀} : Set (EuclideanSpace ℝ (Fin 2))) :=
      ({-e₀, e₀} : Set (EuclideanSpace ℝ (Fin 2))).toFinite.isClosed
    simp [μ, add_apply, smul_apply, Measure.dirac_apply' _ hclosed.measurableSet.compl]
  have hμc : IsCentered μ := by
    rw [isCentered_iff]; refine ⟨hprob_μ, hμs.integrable_norm, ?_⟩
    have hint1 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x)
        (ENNReal.ofReal (1 / 2) • Measure.dirac (-e₀)) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
    have hint2 : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ x)
        (ENNReal.ofReal (1 / 2) • Measure.dirac e₀) :=
      (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
    rw [integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
      integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal (by norm_num), smul_neg, neg_add_cancel]
  refine ⟨μ, ν, hμc, hμs, isCentered_dirac_zero 2, hasCompactSupportMeasure_dirac 0, ?_⟩
  let ξ : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • e₀
  have hinner : ⟪ξ, e₀⟫ = 1 / 2 := by
    simp [ξ, inner_smul_left, e₀]
  have hint_exp (a : EuclideanSpace ℝ (Fin 2)) :
      Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp ((-(2 * Real.pi * ⟪ξ, x⟫) : ℝ) * Complex.I))
        (ENNReal.ofReal (1 / 2) • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_lt_top.ne
  have hhat_μ : measureFourierTransform μ ξ = -1 := by
    rw [measureFourierTransform_apply, integral_add_measure (hint_exp (-e₀)) (hint_exp e₀),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      ENNReal.toReal_ofReal (by norm_num)]
    simp only [inner_neg_right, hinner, Complex.real_smul]
    rw [show (-(2 * Real.pi * -(1 / 2 : ℝ)) : ℝ) = Real.pi by ring,
      show (-(2 * Real.pi * (1 / 2 : ℝ)) : ℝ) = -Real.pi by ring,
      show ((-Real.pi : ℝ) : ℂ) * Complex.I = -(Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    norm_num
  have hhat_ν : measureFourierTransform ν ξ = 1 := by
    simp [ν]
  rw [signedFourierDiff_apply, hhat_μ, hhat_ν]
  norm_num

/-- Positive and negative sign witnesses for `lopesConstant` on `n = 2`. -/
theorem lopesConstant_sign_witnesses_fin_two :
    lopesConstant 2 1 < 0 ∧ 0 < lopesConstant 2 3 :=
  ⟨lopesConstant_neg_of_Ioo ⟨zero_lt_one, by norm_num⟩,
    lopesConstant_pos_of_Ioo ⟨by norm_num, by norm_num⟩⟩

/-- Active strict-convexity and strict-concavity witnesses on `EuclideanSpace ℝ (Fin 2)` using
distinct centered compactly supported measures `sphericalShell 2 1` and `Measure.dirac 0`. -/
theorem strictConvex_and_strictConcave_witness_fin_two :
    let μ₀ : Measure (EuclideanSpace ℝ (Fin 2)) := sphericalShell 2 1
    let μ₁ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac 0
    let mix : Measure (EuclideanSpace ℝ (Fin 2)) :=
      ENNReal.ofReal (1 - (1 / 2 : ℝ)) • μ₀ + ENNReal.ofReal (1 / 2 : ℝ) • μ₁
    interactionEnergy (interactionKernel 3 2) mix <
        ((1 - (1 / 2 : ℝ) : ℝ) : EReal) * interactionEnergy (interactionKernel 3 2) μ₀ +
          ((1 / 2 : ℝ) : EReal) * interactionEnergy (interactionKernel 3 2) μ₁ ∧
      ((1 - (1 / 2 : ℝ) : ℝ) : EReal) * interactionEnergy (powerKernel 1) μ₀ +
          ((1 / 2 : ℝ) : EReal) * interactionEnergy (powerKernel 1) μ₁ <
        interactionEnergy (powerKernel 1) mix := by
  intro μ₀ μ₁ mix
  have hne : μ₀ ≠ μ₁ := by
    intro h
    have h0 := congrArg (fun ν : Measure (EuclideanSpace ℝ (Fin 2)) ↦ ν {0}) h
    have hdir : μ₁ {0} = 1 := by simp [μ₁]
    have hsh : μ₀ {0} = 0 := by
      have hs := support_sphericalShell (n := 2) (R := 1) (by norm_num)
      have hnot : (0 : EuclideanSpace ℝ (Fin 2)) ∉ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
        simp
      have hcompl : ({0} : Set (EuclideanSpace ℝ (Fin 2))) ⊆ μ₀.supportᶜ := by
        intro x hx
        rw [Set.mem_singleton_iff.mp hx, Set.mem_compl_iff, hs]
        exact hnot
      exact measure_mono_null hcompl
        (hasCompactSupportMeasure_sphericalShell 2 1).measure_compl_support
    rw [hsh, hdir] at h0
    exact zero_ne_one h0
  exact ⟨interactionEnergy_interactionKernel_strictConvex (by norm_num) (by norm_num)
      two_pos le_rfl (by norm_num [Prod.ext_iff]) (by norm_num [Prod.ext_iff])
      (isCentered_sphericalShell 2 1) (hasCompactSupportMeasure_sphericalShell 2 1)
      (isCentered_dirac_zero 2) (hasCompactSupportMeasure_dirac 0)
      hne ⟨by norm_num, by norm_num⟩,
    interactionEnergy_powerKernel_strictConcave ⟨zero_lt_one, by norm_num⟩
      (isCentered_sphericalShell 2 1) (hasCompactSupportMeasure_sphericalShell 2 1)
      (isCentered_dirac_zero 2) (hasCompactSupportMeasure_dirac 0)
      hne ⟨by norm_num, by norm_num⟩⟩

end Witnesses

end Papers.arxiv_2107_11718
