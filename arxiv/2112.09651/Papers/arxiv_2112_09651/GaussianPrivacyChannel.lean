module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qihong Wu, Jinchuan Tang, Shuping Dang,
   Gaojie Chen, "Data Privacy and Utility Trade-Off Based on Mutual Information Neural
   Estimator", arXiv:2112.09651 (v1), https://arxiv.org/abs/2112.09651. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.Gaussian
public import PaperLib.InformationTheory.KullbackLeibler.Laplace
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2112_09651.InferenceMetric
public import Papers.arxiv_2112_09651.PrivacyUtilityTradeOff

import TauCeti.InformationTheory.KullbackLeibler.ChainRule

/-!
# Additive Gaussian and Laplacian Noise Privacy Channels (Sections IV-C and IV-D)

This module formalizes the continuous additive white Gaussian noise (AWGN) privacy channel
$Y = X + Z$ studied in Section IV-D and the additive Laplacian noise privacy channel studied in
Section IV-C of Qihong Wu, Jinchuan Tang, Shuping Dang, and Gaojie Chen, *"Data Privacy and Utility
Trade-Off Based on Mutual Information Neural Estimator"* (`arXiv:2112.09651v1`), under standard
Lean axioms, directly on canonical measure-theoretic Gaussian (`ProbabilityTheory.gaussianReal`),
Laplace (`TauCeti.Probability.laplaceMeasure`), and Markov kernel (`ProbabilityTheory.Kernel`)
carriers.

## Main declarations

* **Additive Gaussian noise kernel (Section IV-D)**: `gaussianAdditiveKernel`,
  `gaussianAdditiveKernel_def`, `instIsMarkovKernelGaussianAdditiveKernel`,
  `gaussianAdditiveKernel_apply`, `gaussianAdditiveKernel_comp_measure`,
  `gaussianAdditiveKernel_comp_gaussianReal`.
* **Exact AWGN mutual information in nats and bits (Section IV-D)**:
  `mutualInfo_gaussianReal_compProd_gaussianAdditiveKernel`,
  `mutualInfo_gaussianReal_compProd_gaussianAdditiveKernel_ne_top`,
  `toReal_mutualInfo_gaussianReal_compProd_gaussianAdditiveKernel`,
  `mutualInfoBits_gaussianReal_compProd_gaussianAdditiveKernel`.
* **Gaussian parameter sensitivity & shift invariance (Section IV-D)**:
  `mutualInfo_gaussianAdditiveKernel_mean_invariant`,
  `mutualInfoBits_gaussianAdditiveKernel_mean_invariant`,
  `mutualInfo_gaussianAdditiveKernel_noiseMean_invariant`,
  `mutualInfo_gaussianAdditiveKernel_strictMono_signalVar`,
  `mutualInfoBits_gaussianAdditiveKernel_strictMono_signalVar`,
  `mutualInfo_gaussianAdditiveKernel_strictAnti_noiseVar`,
  `mutualInfoBits_gaussianAdditiveKernel_strictAnti_noiseVar`,
  `mutualInfo_gaussianAdditiveKernel_paper_std_lt`,
  `klDiv_gaussianReal_shift`.
* **Continuous Gaussian privacy-mechanism witness**:
  `exists_continuous_gaussian_privacy_mechanism_witness`.
* **Additive Laplacian noise kernel & sensitivity (Section IV-C)**:
  `laplaceAdditiveKernel`, `laplaceAdditiveKernel_def`,
  `instIsMarkovKernelLaplaceAdditiveKernel`, `laplaceAdditiveKernel_apply`,
  `mutualInfo_laplaceAdditiveKernel_noiseMean_invariant`,
  `klDiv_laplaceAdditiveKernel_apply_shift`,
  `klDiv_laplaceAdditiveKernel_apply_strictAnti_scale`.

## Source correspondence

* `bare_jrnl.tex` (`arXiv:2112.09651v1`):
  - Section IV-C (*Trade-Off Performance for Different Gaussian and Laplacian Noise Levels*,
    lines 836–865, Figs. 7–8 `DifferentNoise.eps`, `LPvsGAwithDifferentPrivacyAccuracy.eps`):
    additive Laplacian noise mechanism, noise-mean invariance of mutual information, and
    scale/location sensitivity of output divergence.
  - Section IV-D (*Trade-Off Performance for Different Gaussian Parameters*, lines 866–870,
    Fig. 9 `GaussSettingPrivacyAccuracy.eps`): effect of Gaussian noise mean and variance
    parameters (including $\sigma_1 = 0.1117$ vs. $\sigma_2 = 1$) on the mutual information
    $I(X; Y)$ and privacy-utility trade-off under additive Gaussian noise.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2112_09651

open MeasureTheory ProbabilityTheory InformationTheory TauCeti.Probability
open scoped ENNReal NNReal

private lemma log_two_pos_gpc : 0 < Real.log 2 :=
  Real.log_pos (by norm_num)

private lemma mutualInfo_compProd_le_of_map {κ₁ κ₂ : Kernel ℝ ℝ} [IsMarkovKernel κ₁]
    (μX : Measure ℝ) [IsProbabilityMeasure μX] {f : ℝ → ℝ}
    (hf : Measurable f) (hmap : κ₁.map f = κ₂) :
    mutualInfo (μX ⊗ₘ κ₂) ≤ mutualInfo (μX ⊗ₘ κ₁) := by
  have heq : μX ⊗ₘ κ₂ = (μX ⊗ₘ κ₁).map (Prod.map id f) := by
    rw [← hmap]
    ext s hs
    rw [Measure.compProd_apply hs, Measure.map_apply (measurable_id.prodMap hf) hs,
      Measure.compProd_apply (measurable_id.prodMap hf hs)]
    refine lintegral_congr fun x ↦ ?_
    rw [Kernel.map_apply _ hf, Measure.map_apply hf (measurable_prodMk_left hs)]
    rfl
  rw [heq]
  exact mutualInfo_map_prodMap_le (μX ⊗ₘ κ₁) measurable_id hf

/-! ### Additive Gaussian Noise Markov Kernel (Section IV-D) -/

section AdditiveGaussianKernel

/-- **Additive Gaussian noise Markov kernel** (Section IV-D): maps input $x \in \mathbb{R}$ to
the distribution of $x + Z$ where $Z \sim \mathcal{N}(m_Z, v_Z)$. -/
def gaussianAdditiveKernel (mZ : ℝ) (vZ : ℝ≥0) : Kernel ℝ ℝ :=
  Kernel.map (Kernel.id ×ₖ Kernel.const ℝ (gaussianReal mZ vZ)) (fun p : ℝ × ℝ ↦ p.1 + p.2)

/-- Definitional unfolding of `gaussianAdditiveKernel`. -/
lemma gaussianAdditiveKernel_def (mZ : ℝ) (vZ : ℝ≥0) :
    gaussianAdditiveKernel mZ vZ =
      Kernel.map (Kernel.id ×ₖ Kernel.const ℝ (gaussianReal mZ vZ))
        (fun p : ℝ × ℝ ↦ p.1 + p.2) := by rfl

/-- `gaussianAdditiveKernel mZ vZ` is a Markov kernel. -/
instance instIsMarkovKernelGaussianAdditiveKernel (mZ : ℝ) (vZ : ℝ≥0) :
    IsMarkovKernel (gaussianAdditiveKernel mZ vZ) := by
  rw [gaussianAdditiveKernel_def]
  exact Kernel.IsMarkovKernel.map _ (measurable_fst.add measurable_snd)

/-- Applying `gaussianAdditiveKernel mZ vZ` at `x : ℝ` yields `gaussianReal (x + mZ) vZ`. -/
@[simp, grind =]
theorem gaussianAdditiveKernel_apply (mZ : ℝ) (vZ : ℝ≥0) (x : ℝ) :
    gaussianAdditiveKernel mZ vZ x = gaussianReal (x + mZ) vZ := by
  rw [gaussianAdditiveKernel_def,
    Kernel.map_apply (f := fun p : ℝ × ℝ ↦ p.1 + p.2) _ (measurable_fst.add measurable_snd),
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply]
  have hdirac : (Measure.dirac x).prod (gaussianReal mZ vZ) =
      (gaussianReal mZ vZ).map (fun z : ℝ ↦ (x, z)) := by
    rw [Measure.dirac_prod]
  have hm1 : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := measurable_fst.add measurable_snd
  have hm2 : Measurable (fun z : ℝ ↦ (x, z)) := measurable_const.prodMk measurable_id
  rw [hdirac, Measure.map_map hm1 hm2]
  have hadd : (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘ (fun z : ℝ ↦ (x, z)) = (x + ·) := rfl
  rw [hadd, gaussianReal_map_const_add, add_comm]

/-- Pushing any input distribution `μ` through `gaussianAdditiveKernel mZ vZ` yields the
convolution `μ ∗ gaussianReal mZ vZ`. -/
@[simp, grind =]
theorem gaussianAdditiveKernel_comp_measure (μ : Measure ℝ) (mZ : ℝ) (vZ : ℝ≥0) :
    gaussianAdditiveKernel mZ vZ ∘ₘ μ = μ ∗ gaussianReal mZ vZ := by
  ext s hs
  have hm1 : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := measurable_fst.add measurable_snd
  rw [Measure.bind_apply hs (Kernel.aemeasurable _),
    Measure.conv, Measure.map_apply hm1 hs]
  have hprod : (μ.prod (gaussianReal mZ vZ)) ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s) =
      ∫⁻ x, gaussianReal mZ vZ (Prod.mk x ⁻¹' ((fun p : ℝ × ℝ ↦ p.1 + p.2) ⁻¹' s)) ∂μ :=
    Measure.prod_apply (hm1 hs)
  rw [hprod]
  refine lintegral_congr fun x ↦ ?_
  rw [gaussianAdditiveKernel_apply, add_comm x mZ, ← gaussianReal_map_const_add,
    Measure.map_apply (measurable_const_add x) hs]
  rfl

/-- Pushing a Gaussian input `gaussianReal mX vX` through `gaussianAdditiveKernel mZ vZ` yields
`gaussianReal (mX + mZ) (vX + vZ)`. -/
theorem gaussianAdditiveKernel_comp_gaussianReal (mX mZ : ℝ) (vX vZ : ℝ≥0) :
    gaussianAdditiveKernel mZ vZ ∘ₘ gaussianReal mX vX = gaussianReal (mX + mZ) (vX + vZ) := by
  rw [gaussianAdditiveKernel_comp_measure, gaussianReal_conv_gaussianReal]

end AdditiveGaussianKernel

/-! ### Exact Measure-Theoretic AWGN Mutual Information (Section IV-D) -/

section AWGNMutualInformation

/-- **Exact AWGN mutual information in nats** (Section IV-D): for $X \sim \mathcal{N}(m_X, v_X)$
and $Y = X + Z$ with independent $Z \sim \mathcal{N}(m_Z, v_Z)$ ($v_Z > 0$), the canonical
measure-theoretic mutual information equals
$I(X; Y) = \frac{1}{2} \ln\left(1 + \frac{v_X}{v_Z}\right)$. -/
theorem mutualInfo_gaussianReal_compProd_gaussianAdditiveKernel (mX mZ : ℝ) (vX : ℝ≥0)
    {vZ : ℝ≥0} (hvZ : vZ ≠ 0) :
    mutualInfo (gaussianReal mX vX ⊗ₘ gaussianAdditiveKernel mZ vZ) =
      ENNReal.ofReal (2⁻¹ * Real.log (1 + (vX : ℝ) / vZ)) := by
  have hvZ_pos : (0 : ℝ) < (vZ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvZ)
  have hvXZ : vX + vZ ≠ 0 := by
    intro h
    exact hvZ ((add_eq_zero.mp h).2)
  have hvXZ_pos : (0 : ℝ) < ((vX + vZ : ℝ≥0) : ℝ) :=
    NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvXZ)
  have hlint : mutualInfo (gaussianReal mX vX ⊗ₘ gaussianAdditiveKernel mZ vZ) =
      ∫⁻ x, klDiv (gaussianAdditiveKernel mZ vZ x)
        (gaussianAdditiveKernel mZ vZ ∘ₘ gaussianReal mX vX) ∂gaussianReal mX vX := by
    rw [mutualInfo_def, Measure.fst_compProd, Measure.snd_compProd,
      ← Measure.compProd_const, TauCeti.klDiv_compProd_right]
    simp only [Kernel.const_apply]
  rw [hlint, gaussianAdditiveKernel_comp_gaussianReal]
  let f : ℝ → ℝ := fun x ↦
    2⁻¹ * (Real.log (((vX + vZ : ℝ≥0) : ℝ) / vZ) +
      ((vZ : ℝ) + (x - mX) ^ 2) / ((vX + vZ : ℝ≥0) : ℝ) - 1)
  have hf_eq : ∀ x : ℝ,
      klDiv (gaussianAdditiveKernel mZ vZ x) (gaussianReal (mX + mZ) (vX + vZ)) =
        ENNReal.ofReal (f x) := by
    intro x
    rw [gaussianAdditiveKernel_apply, klDiv_gaussianReal _ _ hvZ hvXZ]
    have hsub : (x + mZ) - (mX + mZ) = x - mX := by ring
    rw [hsub]
  simp_rw [hf_eq]
  have hf_nonneg : ∀ x : ℝ, 0 ≤ f x := by
    intro x
    have hto := toReal_klDiv_gaussianReal (x + mZ) (mX + mZ) hvZ hvXZ
    have hsub : (x + mZ) - (mX + mZ) = x - mX := by ring
    rw [hsub] at hto
    dsimp only [f]
    rw [← hto]
    exact ENNReal.toReal_nonneg
  have hf_int : Integrable f (gaussianReal mX vX) := by
    have hsq : Integrable (fun x : ℝ ↦ (x - mX) ^ 2) (gaussianReal mX vX) :=
      integrable_sub_sq_of_memLp_two (memLp_id_gaussianReal 2) mX
    have h1 : Integrable (fun x : ℝ ↦ ((vZ : ℝ) + (x - mX) ^ 2) / ((vX + vZ : ℝ≥0) : ℝ))
        (gaussianReal mX vX) :=
      ((integrable_const (vZ : ℝ)).add hsq).div_const _
    exact (((integrable_const _).add h1).sub (integrable_const 1)).const_mul 2⁻¹
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int (Filter.Eventually.of_forall hf_nonneg)]
  congr 1
  have hsq : Integrable (fun x : ℝ ↦ (x - mX) ^ 2) (gaussianReal mX vX) :=
    integrable_sub_sq_of_memLp_two (memLp_id_gaussianReal 2) mX
  have h1 : Integrable (fun x : ℝ ↦ ((vZ : ℝ) + (x - mX) ^ 2) / ((vX + vZ : ℝ≥0) : ℝ))
      (gaussianReal mX vX) :=
    ((integrable_const (vZ : ℝ)).add hsq).div_const _
  have hint_sq : ∫ x, (x - mX) ^ 2 ∂gaussianReal mX vX = (vX : ℝ) := by
    rw [integral_sub_sq_eq_variance_add_sq (memLp_id_gaussianReal 2) mX,
      variance_id_gaussianReal, integral_id_gaussianReal]
    ring
  have hint_f : ∫ x, f x ∂gaussianReal mX vX =
      2⁻¹ * (Real.log (((vX + vZ : ℝ≥0) : ℝ) / vZ) +
        ((vZ : ℝ) + (vX : ℝ)) / ((vX + vZ : ℝ≥0) : ℝ) - 1) := by
    change ∫ x, 2⁻¹ * (Real.log (((vX + vZ : ℝ≥0) : ℝ) / vZ) +
      ((vZ : ℝ) + (x - mX) ^ 2) / ((vX + vZ : ℝ≥0) : ℝ) - 1) ∂gaussianReal mX vX = _
    rw [integral_const_mul,
      integral_sub
        (f := fun x ↦ Real.log (((vX + vZ : ℝ≥0) : ℝ) / vZ) +
          ((vZ : ℝ) + (x - mX) ^ 2) / ((vX + vZ : ℝ≥0) : ℝ))
        (g := fun _ ↦ (1 : ℝ))
        ((integrable_const _).add h1) (integrable_const 1),
      integral_add
        (f := fun _ ↦ Real.log (((vX + vZ : ℝ≥0) : ℝ) / vZ))
        (g := fun x ↦ ((vZ : ℝ) + (x - mX) ^ 2) / ((vX + vZ : ℝ≥0) : ℝ))
        (integrable_const _) h1,
      integral_div,
      integral_add (f := fun _ ↦ (vZ : ℝ)) (g := fun x ↦ (x - mX) ^ 2)
        (integrable_const (vZ : ℝ)) hsq,
      integral_const, integral_const, integral_const,
      probReal_univ, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      one_mul, one_mul, one_mul, hint_sq]
  rw [hint_f]
  have hratio : ((vX + vZ : ℝ≥0) : ℝ) / (vZ : ℝ) = 1 + (vX : ℝ) / (vZ : ℝ) := by
    push_cast
    field_simp [hvZ_pos.ne']
    ring
  have hone : ((vZ : ℝ) + (vX : ℝ)) / ((vX + vZ : ℝ≥0) : ℝ) = 1 := by
    rw [div_eq_one_iff_eq hvXZ_pos.ne']
    push_cast
    ring
  rw [hratio, hone]
  ring

/-- The AWGN mutual information is finite whenever the noise variance `vZ` is nonzero. -/
theorem mutualInfo_gaussianReal_compProd_gaussianAdditiveKernel_ne_top (mX mZ : ℝ) (vX : ℝ≥0)
    {vZ : ℝ≥0} (hvZ : vZ ≠ 0) :
    mutualInfo (gaussianReal mX vX ⊗ₘ gaussianAdditiveKernel mZ vZ) ≠ ∞ := by
  rw [mutualInfo_gaussianReal_compProd_gaussianAdditiveKernel mX mZ vX hvZ]
  exact ENNReal.ofReal_ne_top

/-- **Real-valued AWGN mutual information in nats** (Section IV-D):
`(mutualInfo (gaussianReal mX vX ⊗ₘ gaussianAdditiveKernel mZ vZ)).toReal =
  2⁻¹ * Real.log (1 + vX / vZ)`. -/
theorem toReal_mutualInfo_gaussianReal_compProd_gaussianAdditiveKernel (mX mZ : ℝ) (vX : ℝ≥0)
    {vZ : ℝ≥0} (hvZ : vZ ≠ 0) :
    (mutualInfo (gaussianReal mX vX ⊗ₘ gaussianAdditiveKernel mZ vZ)).toReal =
      2⁻¹ * Real.log (1 + (vX : ℝ) / vZ) := by
  rw [mutualInfo_gaussianReal_compProd_gaussianAdditiveKernel mX mZ vX hvZ,
    ENNReal.toReal_ofReal]
  have h1 : (1 : ℝ) ≤ 1 + (vX : ℝ) / vZ := le_add_of_nonneg_right (by positivity)
  exact mul_nonneg (by norm_num) (Real.log_nonneg h1)

/-- **Exact AWGN mutual information in bits** (Section IV-D):
`mutualInfoBits (gaussianReal mX vX ⊗ₘ gaussianAdditiveKernel mZ vZ) =
  ENNReal.ofReal (2⁻¹ * Real.logb 2 (1 + vX / vZ))`. -/
theorem mutualInfoBits_gaussianReal_compProd_gaussianAdditiveKernel (mX mZ : ℝ) (vX : ℝ≥0)
    {vZ : ℝ≥0} (hvZ : vZ ≠ 0) :
    mutualInfoBits (gaussianReal mX vX ⊗ₘ gaussianAdditiveKernel mZ vZ) =
      ENNReal.ofReal (2⁻¹ * Real.logb 2 (1 + (vX : ℝ) / vZ)) := by
  rw [mutualInfoBits_def,
    mutualInfo_gaussianReal_compProd_gaussianAdditiveKernel mX mZ vX hvZ,
    ← ENNReal.ofReal_div_of_pos log_two_pos_gpc]
  congr 1
  dsimp only [Real.logb]
  ring

end AWGNMutualInformation

/-! ### Gaussian Parameter Sensitivity & Shift Invariance (Section IV-D) -/

section GaussianSensitivity

/-- **Mean invariance of AWGN mutual information in nats** (Section IV-D): changing the signal
mean `mX` or noise mean `mZ` leaves $I(X; Y)$ unchanged whenever `vZ ≠ 0`. -/
theorem mutualInfo_gaussianAdditiveKernel_mean_invariant (mX₁ mX₂ mZ₁ mZ₂ : ℝ) (vX : ℝ≥0)
    {vZ : ℝ≥0} (hvZ : vZ ≠ 0) :
    mutualInfo (gaussianReal mX₁ vX ⊗ₘ gaussianAdditiveKernel mZ₁ vZ) =
      mutualInfo (gaussianReal mX₂ vX ⊗ₘ gaussianAdditiveKernel mZ₂ vZ) := by
  rw [mutualInfo_gaussianReal_compProd_gaussianAdditiveKernel mX₁ mZ₁ vX hvZ,
    mutualInfo_gaussianReal_compProd_gaussianAdditiveKernel mX₂ mZ₂ vX hvZ]

/-- **Mean invariance of AWGN mutual information in bits** (Section IV-D): changing the signal
mean `mX` or noise mean `mZ` leaves $I^{(2)}(X; Y)$ unchanged whenever `vZ ≠ 0`. -/
theorem mutualInfoBits_gaussianAdditiveKernel_mean_invariant (mX₁ mX₂ mZ₁ mZ₂ : ℝ) (vX : ℝ≥0)
    {vZ : ℝ≥0} (hvZ : vZ ≠ 0) :
    mutualInfoBits (gaussianReal mX₁ vX ⊗ₘ gaussianAdditiveKernel mZ₁ vZ) =
      mutualInfoBits (gaussianReal mX₂ vX ⊗ₘ gaussianAdditiveKernel mZ₂ vZ) := by
  rw [mutualInfoBits_def, mutualInfoBits_def,
    mutualInfo_gaussianAdditiveKernel_mean_invariant mX₁ mX₂ mZ₁ mZ₂ vX hvZ]

private lemma gaussianAdditiveKernel_map_add_const (mZ c : ℝ) (vZ : ℝ≥0) :
    (gaussianAdditiveKernel mZ vZ).map (· + c) = gaussianAdditiveKernel (mZ + c) vZ := by
  ext x s hs
  rw [Kernel.map_apply _ (measurable_add_const c),
    gaussianAdditiveKernel_apply, gaussianAdditiveKernel_apply,
    gaussianReal_map_add_const, add_assoc]

/-- **General input-distribution noise-mean invariance for AWGN** (Section IV-D): for any input
probability measure `μX` on `ℝ`, shifting the Gaussian noise mean from `mZ₁` to `mZ₂` leaves the
mutual information $I(X; X + Z)$ unchanged. -/
theorem mutualInfo_gaussianAdditiveKernel_noiseMean_invariant (μX : Measure ℝ)
    [IsProbabilityMeasure μX] (mZ₁ mZ₂ : ℝ) (vZ : ℝ≥0) :
    mutualInfo (μX ⊗ₘ gaussianAdditiveKernel mZ₁ vZ) =
      mutualInfo (μX ⊗ₘ gaussianAdditiveKernel mZ₂ vZ) := by
  refine le_antisymm ?_ ?_
  · have h := gaussianAdditiveKernel_map_add_const mZ₂ (mZ₁ - mZ₂) vZ
    rw [add_sub_cancel] at h
    exact mutualInfo_compProd_le_of_map μX (measurable_add_const (mZ₁ - mZ₂)) h
  · have h := gaussianAdditiveKernel_map_add_const mZ₁ (mZ₂ - mZ₁) vZ
    rw [add_sub_cancel] at h
    exact mutualInfo_compProd_le_of_map μX (measurable_add_const (mZ₂ - mZ₁)) h

/-- **Strict monotonicity of AWGN mutual information (nats) in the signal variance**
(Section IV-D): for `vX₁ < vX₂` and `vZ ≠ 0`, $I(X_1; Y_1) < I(X_2; Y_2)$. -/
theorem mutualInfo_gaussianAdditiveKernel_strictMono_signalVar (mX mZ : ℝ) {vX₁ vX₂ : ℝ≥0}
    (hvX : vX₁ < vX₂) {vZ : ℝ≥0} (hvZ : vZ ≠ 0) :
    mutualInfo (gaussianReal mX vX₁ ⊗ₘ gaussianAdditiveKernel mZ vZ) <
      mutualInfo (gaussianReal mX vX₂ ⊗ₘ gaussianAdditiveKernel mZ vZ) := by
  have hvZ_pos : (0 : ℝ) < (vZ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvZ)
  have hvX_lt : (vX₁ : ℝ) < (vX₂ : ℝ) := NNReal.coe_lt_coe.mpr hvX
  have h1_pos : (0 : ℝ) < 1 + (vX₁ : ℝ) / vZ := by positivity
  have hlt_arg : 1 + (vX₁ : ℝ) / vZ < 1 + (vX₂ : ℝ) / vZ :=
    add_lt_add_right (div_lt_div_of_pos_right hvX_lt hvZ_pos) 1
  have hlog_lt : Real.log (1 + (vX₁ : ℝ) / vZ) < Real.log (1 + (vX₂ : ℝ) / vZ) :=
    Real.log_lt_log h1_pos hlt_arg
  have h2_pos : (0 : ℝ) < 2⁻¹ * Real.log (1 + (vX₂ : ℝ) / vZ) := by
    have hgt1 : (1 : ℝ) < 1 + (vX₂ : ℝ) / vZ :=
      lt_add_of_pos_right 1 (div_pos (lt_of_le_of_lt (NNReal.coe_nonneg vX₁) hvX_lt) hvZ_pos)
    exact mul_pos (by norm_num) (Real.log_pos hgt1)
  rw [mutualInfo_gaussianReal_compProd_gaussianAdditiveKernel mX mZ vX₁ hvZ,
    mutualInfo_gaussianReal_compProd_gaussianAdditiveKernel mX mZ vX₂ hvZ,
    ENNReal.ofReal_lt_ofReal_iff h2_pos]
  exact mul_lt_mul_of_pos_left hlog_lt (by norm_num)

/-- **Strict monotonicity of AWGN mutual information (bits) in the signal variance**
(Section IV-D): for `vX₁ < vX₂` and `vZ ≠ 0`, $I^{(2)}(X_1; Y_1) < I^{(2)}(X_2; Y_2)$. -/
theorem mutualInfoBits_gaussianAdditiveKernel_strictMono_signalVar (mX mZ : ℝ) {vX₁ vX₂ : ℝ≥0}
    (hvX : vX₁ < vX₂) {vZ : ℝ≥0} (hvZ : vZ ≠ 0) :
    mutualInfoBits (gaussianReal mX vX₁ ⊗ₘ gaussianAdditiveKernel mZ vZ) <
      mutualInfoBits (gaussianReal mX vX₂ ⊗ₘ gaussianAdditiveKernel mZ vZ) := by
  have hinv0 : (ENNReal.ofReal (Real.log 2))⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  have hinvT : (ENNReal.ofReal (Real.log 2))⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr log_two_pos_gpc).ne'
  rw [mutualInfoBits_def, mutualInfoBits_def, div_eq_mul_inv, div_eq_mul_inv,
    mul_comm _ (ENNReal.ofReal (Real.log 2))⁻¹,
    mul_comm _ (ENNReal.ofReal (Real.log 2))⁻¹]
  exact ENNReal.mul_lt_mul_right hinv0 hinvT
    (mutualInfo_gaussianAdditiveKernel_strictMono_signalVar mX mZ hvX hvZ)

/-- **Strict antitonicity of AWGN mutual information (nats) in the noise variance**
(Section IV-D): for `vX ≠ 0` and `0 < vZ₁ < vZ₂`, larger additive noise variance strictly
decreases mutual information: $I(X; X + Z_2) < I(X; X + Z_1)$. -/
theorem mutualInfo_gaussianAdditiveKernel_strictAnti_noiseVar (mX mZ : ℝ) {vX : ℝ≥0}
    (hvX : vX ≠ 0) {vZ₁ vZ₂ : ℝ≥0} (hvZ₁ : vZ₁ ≠ 0) (hvZ : vZ₁ < vZ₂) :
    mutualInfo (gaussianReal mX vX ⊗ₘ gaussianAdditiveKernel mZ vZ₂) <
      mutualInfo (gaussianReal mX vX ⊗ₘ gaussianAdditiveKernel mZ vZ₁) := by
  have hvZ₂ : vZ₂ ≠ 0 := (pos_of_gt hvZ).ne'
  have hvX_pos : (0 : ℝ) < (vX : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvX)
  have hvZ₁_pos : (0 : ℝ) < (vZ₁ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvZ₁)
  have hvZ_lt : (vZ₁ : ℝ) < (vZ₂ : ℝ) := NNReal.coe_lt_coe.mpr hvZ
  have h2_pos : (0 : ℝ) < 1 + (vX : ℝ) / vZ₂ := by positivity
  have hlt_arg : 1 + (vX : ℝ) / vZ₂ < 1 + (vX : ℝ) / vZ₁ :=
    add_lt_add_right (div_lt_div_of_pos_left hvX_pos hvZ₁_pos hvZ_lt) 1
  have hlog_lt : Real.log (1 + (vX : ℝ) / vZ₂) < Real.log (1 + (vX : ℝ) / vZ₁) :=
    Real.log_lt_log h2_pos hlt_arg
  have h1_pos : (0 : ℝ) < 2⁻¹ * Real.log (1 + (vX : ℝ) / vZ₁) := by
    have hgt1 : (1 : ℝ) < 1 + (vX : ℝ) / vZ₁ :=
      lt_add_of_pos_right 1 (div_pos hvX_pos hvZ₁_pos)
    exact mul_pos (by norm_num) (Real.log_pos hgt1)
  rw [mutualInfo_gaussianReal_compProd_gaussianAdditiveKernel mX mZ vX hvZ₂,
    mutualInfo_gaussianReal_compProd_gaussianAdditiveKernel mX mZ vX hvZ₁,
    ENNReal.ofReal_lt_ofReal_iff h1_pos]
  exact mul_lt_mul_of_pos_left hlog_lt (by norm_num)

/-- **Strict antitonicity of AWGN mutual information (bits) in the noise variance**
(Section IV-D): for `vX ≠ 0` and `0 < vZ₁ < vZ₂`, $I^{(2)}(X; X + Z_2) < I^{(2)}(X; X + Z_1)$. -/
theorem mutualInfoBits_gaussianAdditiveKernel_strictAnti_noiseVar (mX mZ : ℝ) {vX : ℝ≥0}
    (hvX : vX ≠ 0) {vZ₁ vZ₂ : ℝ≥0} (hvZ₁ : vZ₁ ≠ 0) (hvZ : vZ₁ < vZ₂) :
    mutualInfoBits (gaussianReal mX vX ⊗ₘ gaussianAdditiveKernel mZ vZ₂) <
      mutualInfoBits (gaussianReal mX vX ⊗ₘ gaussianAdditiveKernel mZ vZ₁) := by
  have hinv0 : (ENNReal.ofReal (Real.log 2))⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  have hinvT : (ENNReal.ofReal (Real.log 2))⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr log_two_pos_gpc).ne'
  rw [mutualInfoBits_def, mutualInfoBits_def, div_eq_mul_inv, div_eq_mul_inv,
    mul_comm _ (ENNReal.ofReal (Real.log 2))⁻¹,
    mul_comm _ (ENNReal.ofReal (Real.log 2))⁻¹]
  exact ENNReal.mul_lt_mul_right hinv0 hinvT
    (mutualInfo_gaussianAdditiveKernel_strictAnti_noiseVar mX mZ hvX hvZ₁ hvZ)

/-- **Concrete Gaussian noise standard-deviation comparison** (Section IV-D): for any signal mean
`mX`, signal variance `vX ≠ 0`, and noise mean `mZ`, increasing the noise standard deviation from
$\sigma_1 = 0.1117$ to the standard Gaussian $\sigma_2 = 1$ strictly decreases mutual information:
$I(X; X + Z_{\sigma_2=1}) < I(X; X + Z_{\sigma_1=0.1117})$. -/
theorem mutualInfo_gaussianAdditiveKernel_paper_std_lt (mX mZ : ℝ) {vX : ℝ≥0} (hvX : vX ≠ 0) :
    mutualInfo (gaussianReal mX vX ⊗ₘ gaussianAdditiveKernel mZ 1) <
      mutualInfo
        (gaussianReal mX vX ⊗ₘ
          gaussianAdditiveKernel mZ ⟨(0.1117 : ℝ) ^ 2, by positivity⟩) := by
  let vZ₁ : ℝ≥0 := ⟨(0.1117 : ℝ) ^ 2, by positivity⟩
  have hvZ₁ : vZ₁ ≠ 0 := by
    rw [← NNReal.coe_ne_zero]
    change (0.1117 : ℝ) ^ 2 ≠ 0
    norm_num
  have hvZ : vZ₁ < 1 := by
    rw [← NNReal.coe_lt_coe]
    change (0.1117 : ℝ) ^ 2 < 1
    norm_num
  exact mutualInfo_gaussianAdditiveKernel_strictAnti_noiseVar mX mZ hvX hvZ₁ hvZ

/-- **Translation invariance of Gaussian KL divergence** (Section IV-D): shifting both means by
`c : ℝ` leaves `klDiv` unchanged for nonzero variances `v₁ ≠ 0` and `v₂ ≠ 0`. -/
theorem klDiv_gaussianReal_shift (m₁ m₂ c : ℝ) {v₁ v₂ : ℝ≥0} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    klDiv (gaussianReal (m₁ + c) v₁) (gaussianReal (m₂ + c) v₂) =
      klDiv (gaussianReal m₁ v₁) (gaussianReal m₂ v₂) := by
  rw [klDiv_gaussianReal _ _ hv₁ hv₂, klDiv_gaussianReal _ _ hv₁ hv₂]
  have hsub : (m₁ + c) - (m₂ + c) = m₁ - m₂ := by ring
  rw [hsub]

end GaussianSensitivity

/-! ### Continuous Gaussian Privacy-Mechanism Witness -/

section ContinuousGaussianWitness

private lemma gaussianReal_Iio_add_Ioi_eq_one (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    gaussianReal m v (Set.Iio 0) + gaussianReal m v (Set.Ioi 0) = 1 := by
  have hzero : gaussianReal m v ({0} : Set ℝ) = 0 := by
    have _ : NullSingletonClass (gaussianReal m v) := nullSingletonClass_gaussianReal hv
    exact measure_singleton 0
  have huniv : (Set.Iio (0 : ℝ) ∪ {0}) ∪ Set.Ioi 0 = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Ioi, Set.mem_univ,
      iff_true]
    rcases lt_trichotomy x 0 with h | rfl | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr h
  have h1 : gaussianReal m v ((Set.Iio (0 : ℝ) ∪ {0}) ∪ Set.Ioi 0) = 1 := by
    rw [huniv, measure_univ]
  rw [measure_union (Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff] at hx1
    simp only [Set.mem_Ioi] at hx2
    rcases hx1 with hx1 | hx1 <;> linarith) measurableSet_Ioi,
    measure_union (Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
      simp only [Set.mem_Iio] at hx1
      simp only [Set.mem_singleton_iff] at hx2
      linarith) (measurableSet_singleton 0), hzero, add_zero] at h1
  exact h1

private lemma gaussianReal_zero_two_Ioi :
    gaussianReal 0 2 (Set.Ioi 0) = 2⁻¹ := by
  have hv : (2 : ℝ≥0) ≠ 0 := by norm_num
  have hneg : (gaussianReal 0 2).map (fun x : ℝ ↦ -x) = gaussianReal 0 2 := by
    simpa using (gaussianReal_map_neg (μ := 0) (v := 2))
  have hiio : gaussianReal 0 2 (Set.Iio 0) = gaussianReal 0 2 (Set.Ioi 0) := by
    conv_rhs => rw [← hneg]
    rw [Measure.map_apply measurable_neg measurableSet_Ioi]
    congr 1
    ext x
    simp
  have hsum := gaussianReal_Iio_add_Ioi_eq_one 0 hv
  rw [hiio, ← two_mul] at hsum
  calc
    gaussianReal 0 2 (Set.Ioi 0) = 2⁻¹ * (2 * gaussianReal 0 2 (Set.Ioi 0)) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
    _ = 2⁻¹ := by rw [hsum, mul_one]

private lemma gaussianReal_Ioi_symm (x : ℝ) :
    (gaussianReal (-x) 1).real (Set.Ioi 0) = 1 - (gaussianReal x 1).real (Set.Ioi 0) := by
  have hneg : (gaussianReal x 1).map (fun z : ℝ ↦ -z) = gaussianReal (-x) 1 :=
    gaussianReal_map_neg
  have hiio : gaussianReal (-x) 1 (Set.Ioi 0) = gaussianReal x 1 (Set.Iio 0) := by
    rw [← hneg, Measure.map_apply measurable_neg measurableSet_Ioi]
    congr 1
    ext z
    simp
  have hsum := gaussianReal_Iio_add_Ioi_eq_one x one_ne_zero
  have hreal := congrArg ENNReal.toReal hsum
  rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), ENNReal.toReal_one] at hreal
  rw [Measure.real, Measure.real, hiio]
  linarith

private lemma gaussianReal_one_one_Ioi_gt_half :
    (2 : ℝ)⁻¹ < (gaussianReal 1 1).real (Set.Ioi 0) := by
  have hshift : gaussianReal 1 1 (Set.Ioi 0) = gaussianReal 0 1 (Set.Ioi (-1)) := by
    have hmap : (gaussianReal 0 1).map (· + 1) = gaussianReal 1 1 := by
      simpa using (gaussianReal_map_add_const (μ := 0) (v := 1) 1)
    rw [← hmap, Measure.map_apply (measurable_add_const 1) measurableSet_Ioi]
    congr 1
    ext z
    simp only [Set.mem_preimage, Set.mem_Ioi]
    constructor <;> intro h <;> linarith
  have hhalf : (gaussianReal 0 1).real (Set.Ioi 0) = 2⁻¹ := by
    have hneg : (gaussianReal 0 1).map (fun z : ℝ ↦ -z) = gaussianReal 0 1 := by
      simpa using (gaussianReal_map_neg (μ := 0) (v := 1))
    have hiio : gaussianReal 0 1 (Set.Iio 0) = gaussianReal 0 1 (Set.Ioi 0) := by
      conv_rhs => rw [← hneg]
      rw [Measure.map_apply measurable_neg measurableSet_Ioi]
      congr 1
      ext z
      simp
    have hsum := gaussianReal_Iio_add_Ioi_eq_one 0 one_ne_zero
    have hreal := congrArg ENNReal.toReal hsum
    rw [hiio, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_one] at hreal
    rw [Measure.real]
    linarith
  have hsplit : Set.Ioi (-1 : ℝ) = Set.Ioc (-1) 0 ∪ Set.Ioi 0 :=
    (Set.Ioc_union_Ioi_eq_Ioi (by norm_num)).symm
  have hdisj : Disjoint (Set.Ioc (-1 : ℝ) 0) (Set.Ioi 0) :=
    Set.Ioc_disjoint_Ioi_same
  have hunion : (gaussianReal 0 1).real (Set.Ioi (-1)) =
      (gaussianReal 0 1).real (Set.Ioc (-1) 0) + (gaussianReal 0 1).real (Set.Ioi 0) := by
    rw [hsplit]
    exact measureReal_union hdisj measurableSet_Ioi
  have hpos_ioc : 0 < (gaussianReal 0 1).real (Set.Ioc (-1) 0) := by
    rw [Measure.real]
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    intro hzero
    have hvol : volume (Set.Ioc (-1 : ℝ) 0) = 0 :=
      gaussianReal_absolutelyContinuous' 0 one_ne_zero hzero
    rw [Real.volume_Ioc] at hvol
    norm_num at hvol
  rw [Measure.real, hshift, ← Measure.real, hunion, hhalf]
  linarith

private lemma gaussianReal_Ioi_mono {x₁ x₂ : ℝ} (hx : x₁ ≤ x₂) :
    (gaussianReal x₁ 1).real (Set.Ioi 0) ≤ (gaussianReal x₂ 1).real (Set.Ioi 0) := by
  have hshift : ∀ x : ℝ, gaussianReal x 1 (Set.Ioi 0) = gaussianReal 0 1 (Set.Ioi (-x)) := by
    intro x
    have hmap : (gaussianReal 0 1).map (· + x) = gaussianReal x 1 := by
      simpa using (gaussianReal_map_add_const (μ := 0) (v := 1) x)
    rw [← hmap, Measure.map_apply (measurable_add_const x) measurableSet_Ioi]
    congr 1
    ext z
    simp only [Set.mem_preimage, Set.mem_Ioi]
    constructor <;> intro h <;> linarith
  rw [Measure.real, Measure.real, hshift x₁, hshift x₂]
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono (Set.Ioi_subset_Ioi (neg_le_neg hx)))

/-- **Non-degenerate continuous Gaussian privacy-mechanism witness** (Section II & Section IV-D):
taking $X \sim \mathcal{N}(0, 1)$, $S = X + Z_1$ with $Z_1 \sim \mathcal{N}(0, 1)$, and
$Y = X + Z_2$ with $Z_2 \sim \mathcal{N}(0, 1)$ yields a genuine continuous Markov chain
$S \to X \to Y$ with strictly positive privacy leakage $0 < I(S; Y)$, data-processing bound
$I(S; Y) \le I(X; Y)$, and finite utility $I(X; Y) < \infty$. -/
theorem exists_continuous_gaussian_privacy_mechanism_witness :
    ∃ (ρ : Measure (ℝ × ℝ)) (κ : Kernel ℝ ℝ),
      IsProbabilityMeasure ρ ∧ IsMarkovKernel κ ∧
      0 < mutualInfo (privacyMechanismJointSY ρ κ) ∧
      mutualInfo (privacyMechanismJointSY ρ κ) ≤ mutualInfo (privacyMechanismJointXY ρ κ) ∧
      mutualInfo (privacyMechanismJointXY ρ κ) < ∞ := by
  let μ₀ : Measure ℝ := gaussianReal 0 1
  let κ₀ : Kernel ℝ ℝ := gaussianAdditiveKernel 0 1
  let ρ : Measure (ℝ × ℝ) := (μ₀ ⊗ₘ κ₀).map Prod.swap
  have hρ_prob : IsProbabilityMeasure ρ := by
    dsimp only [ρ]
    infer_instance
  have hκ_markov : IsMarkovKernel κ₀ := inferInstance
  have hρ_snd : ρ.snd = μ₀ := by
    rw [Measure.snd_map_swap, Measure.fst_compProd]
  have hρ_fst : ρ.fst = gaussianReal 0 2 := by
    rw [Measure.fst_map_swap, Measure.snd_compProd, gaussianAdditiveKernel_comp_gaussianReal]
    norm_num
  have hXY_eq : privacyMechanismJointXY ρ κ₀ = μ₀ ⊗ₘ κ₀ := by
    rw [privacyMechanismJointXY_def, hρ_snd]
  have hXY_lt_top : mutualInfo (privacyMechanismJointXY ρ κ₀) < ∞ := by
    rw [hXY_eq, lt_top_iff_ne_top]
    exact mutualInfo_gaussianReal_compProd_gaussianAdditiveKernel_ne_top 0 0 1 one_ne_zero
  have hdpi : mutualInfo (privacyMechanismJointSY ρ κ₀) ≤
      mutualInfo (privacyMechanismJointXY ρ κ₀) := by
    rw [hXY_eq]
    exact mutualInfo_privacyMechanismJointSY_le_utility μ₀ κ₀ κ₀
  refine ⟨ρ, κ₀, hρ_prob, hκ_markov, ?_, hdpi, hXY_lt_top⟩
  rw [pos_iff_ne_zero]
  intro hzero
  have hindep : privacyMechanismJointSY ρ κ₀ =
      (privacyMechanismJointSY ρ κ₀).fst.prod (privacyMechanismJointSY ρ κ₀).snd :=
    mutualInfo_eq_zero_iff.mp hzero
  have hsy_fst : (privacyMechanismJointSY ρ κ₀).fst = gaussianReal 0 2 := by
    rw [fst_privacyMechanismJointSY, hρ_fst]
  have hsy_snd : (privacyMechanismJointSY ρ κ₀).snd = gaussianReal 0 2 := by
    rw [snd_privacyMechanismJointSY, hρ_snd, gaussianAdditiveKernel_comp_gaussianReal]
    norm_num
  have hprod_val : ((privacyMechanismJointSY ρ κ₀).fst.prod
      (privacyMechanismJointSY ρ κ₀).snd) (Set.Ioi 0 ×ˢ Set.Ioi 0) = 4⁻¹ := by
    rw [hsy_fst, hsy_snd, Measure.prod_prod, gaussianReal_zero_two_Ioi,
      ← ENNReal.mul_inv (by norm_num) (by norm_num)]
    norm_num
  have hquad_meas : MeasurableSet (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
    measurableSet_Ioi.prod measurableSet_Ioi
  have hsy_val : privacyMechanismJointSY ρ κ₀ (Set.Ioi 0 ×ˢ Set.Ioi 0) =
      ∫⁻ x, gaussianReal x 1 (Set.Ioi 0) * gaussianReal x 1 (Set.Ioi 0) ∂μ₀ := by
    rw [privacyMechanismJointSY_def,
      Measure.bind_apply hquad_meas (Kernel.aemeasurable _)]
    have hker : ∀ sx : ℝ × ℝ, (Kernel.id (mα := inferInstance) ∥ₖ κ₀) sx (Set.Ioi 0 ×ˢ Set.Ioi 0) =
        (Set.Ioi (0 : ℝ)).indicator 1 sx.1 * gaussianReal sx.2 1 (Set.Ioi 0) := by
      intro sx
      rw [Kernel.parallelComp_apply, Kernel.id_apply, Measure.prod_prod,
        Measure.dirac_apply' _ measurableSet_Ioi, gaussianAdditiveKernel_apply, add_zero]
    simp_rw [hker]
    have hmeas_fun : Measurable (fun sx : ℝ × ℝ ↦
        (Set.Ioi (0 : ℝ)).indicator 1 sx.1 * gaussianReal sx.2 1 (Set.Ioi 0)) := by
      refine (Measurable.indicator measurable_const measurableSet_Ioi |>.comp measurable_fst).mul ?_
      exact (Measure.measurable_coe measurableSet_Ioi).comp
        (measurable_gaussianReal.comp (measurable_snd.prodMk measurable_const))
    rw [lintegral_map hmeas_fun measurable_swap]
    have hmeas_swap : Measurable (fun xs : ℝ × ℝ ↦
        (Set.Ioi (0 : ℝ)).indicator 1 xs.2 * gaussianReal xs.1 1 (Set.Ioi 0)) :=
      hmeas_fun.comp measurable_swap
    dsimp only [Prod.swap]
    rw [Measure.lintegral_compProd hmeas_swap]
    refine lintegral_congr fun x ↦ ?_
    dsimp only
    rw [lintegral_mul_const' _ _ (measure_ne_top _ _),
      lintegral_indicator_one measurableSet_Ioi, gaussianAdditiveKernel_apply, add_zero]
  let p : ℝ → ℝ := fun x ↦ (gaussianReal x 1).real (Set.Ioi 0)
  have hp_meas : Measurable p :=
    ((Measure.measurable_coe measurableSet_Ioi).comp
      (measurable_gaussianReal.comp (measurable_id.prodMk measurable_const))).ennreal_toReal
  have hp_nonneg : ∀ x, 0 ≤ p x := fun _ ↦ measureReal_nonneg
  have hp_le_one : ∀ x, p x ≤ 1 := fun _ ↦ measureReal_le_one
  have hp_sq_int : Integrable (fun x ↦ p x ^ 2) μ₀ :=
    Integrable.of_bound (hp_meas.pow_const 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [hp_nonneg x, hp_le_one x])
  have hp_dev_int : Integrable (fun x ↦ (p x - 2⁻¹) ^ 2) μ₀ :=
    Integrable.of_bound ((hp_meas.sub measurable_const).pow_const 2).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [hp_nonneg x, hp_le_one x])
  have hneg_μ₀ : μ₀.map (fun x : ℝ ↦ -x) = μ₀ := by
    simpa [μ₀] using (gaussianReal_map_neg (μ := 0) (v := 1))
  have hp_symm_int : ∫ x, p (-x) ^ 2 ∂μ₀ = ∫ x, p x ^ 2 ∂μ₀ := by
    conv_rhs => rw [← hneg_μ₀]
    rw [integral_map measurable_neg.aemeasurable
      (hp_meas.pow_const 2).aestronglyMeasurable]
  have hp_neg_sq_int : Integrable (fun x ↦ p (-x) ^ 2) μ₀ := by
    have h1 : Integrable (fun x ↦ p x ^ 2) (μ₀.map Neg.neg) := by
      rwa [show (Neg.neg : ℝ → ℝ) = fun x : ℝ ↦ -x from rfl, hneg_μ₀]
    exact h1.comp_measurable measurable_neg
  have hp_id : ∫ x, p x ^ 2 ∂μ₀ = (∫ x, (p x - 2⁻¹) ^ 2 ∂μ₀) + 4⁻¹ := by
    have havg : (∫ x, p x ^ 2 ∂μ₀) + (∫ x, p (-x) ^ 2 ∂μ₀) =
        ∫ x, (p x ^ 2 + p (-x) ^ 2) ∂μ₀ :=
      (integral_add hp_sq_int hp_neg_sq_int).symm
    have hpt : ∀ x, p x ^ 2 + p (-x) ^ 2 = 2 * ((p x - 2⁻¹) ^ 2 + 4⁻¹) := by
      intro x
      dsimp only [p]
      rw [gaussianReal_Ioi_symm x]
      ring
    simp_rw [hpt] at havg
    rw [hp_symm_int, integral_const_mul,
      integral_add hp_dev_int (integrable_const _), integral_const, probReal_univ,
      smul_eq_mul, one_mul] at havg
    linarith
  let δ : ℝ := (p 1 - 2⁻¹) ^ 2
  have hδ_pos : 0 < δ := sq_pos_of_pos (sub_pos.mpr gaussianReal_one_one_Ioi_gt_half)
  have hsub_set : Set.Ioi (1 : ℝ) ⊆ {x : ℝ | δ ≤ (p x - 2⁻¹) ^ 2} := by
    intro x hx
    simp only [Set.mem_Ioi] at hx
    simp only [Set.mem_ofPred_eq, δ]
    have hmono := gaussianReal_Ioi_mono hx.le
    have h0 : 0 < p 1 - 2⁻¹ := sub_pos.mpr gaussianReal_one_one_Ioi_gt_half
    nlinarith
  have hioi1_pos : 0 < μ₀.real (Set.Ioi 1) := by
    rw [Measure.real_def]
    refine ENNReal.toReal_pos ?_ (measure_ne_top _ _)
    intro h0
    have hvol : volume (Set.Ioi (1 : ℝ)) = 0 :=
      gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
    simp at hvol
  have hdev_pos : 0 < ∫ x, (p x - 2⁻¹) ^ 2 ∂μ₀ := by
    have hmarkov := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _) hp_dev_int δ
    have hmeas_le : μ₀.real (Set.Ioi 1) ≤ μ₀.real {x : ℝ | δ ≤ (p x - 2⁻¹) ^ 2} :=
      measureReal_mono hsub_set
    have hprod_pos : 0 < δ * μ₀.real (Set.Ioi 1) := mul_pos hδ_pos hioi1_pos
    nlinarith
  have hsy_real_gt : (4 : ℝ)⁻¹ < (privacyMechanismJointSY ρ κ₀).real (Set.Ioi 0 ×ˢ Set.Ioi 0) := by
    have hconv : ∫⁻ x, gaussianReal x 1 (Set.Ioi 0) * gaussianReal x 1 (Set.Ioi 0) ∂μ₀ =
        ENNReal.ofReal (∫ x, p x ^ 2 ∂μ₀) := by
      rw [ofReal_integral_eq_lintegral_ofReal hp_sq_int
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)]
      refine lintegral_congr fun x ↦ ?_
      have hx_eq : gaussianReal x 1 (Set.Ioi 0) = ENNReal.ofReal (p x) := by
        dsimp only [p]
        rw [Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
      rw [hx_eq, ← ENNReal.ofReal_mul (hp_nonneg x), ← sq]
    rw [Measure.real_def, hsy_val, hconv,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _), hp_id]
    linarith
  have hprod_real : ((privacyMechanismJointSY ρ κ₀).fst.prod
      (privacyMechanismJointSY ρ κ₀).snd).real (Set.Ioi 0 ×ˢ Set.Ioi 0) = 4⁻¹ := by
    rw [Measure.real_def, hprod_val]
    norm_num
  rw [hindep] at hsy_real_gt
  linarith

end ContinuousGaussianWitness

/-! ### Additive Laplacian Noise Channel & Divergence Sensitivity (Section IV-C) -/

section AdditiveLaplaceKernel

/-- **Additive Laplacian noise Markov kernel** (Section IV-C): maps input $x \in \mathbb{R}$ to
the distribution of $x + Z$ where $Z \sim \mathrm{Laplace}(m_Z, b_Z)$ with scale $b_Z > 0$. -/
def laplaceAdditiveKernel (mZ : ℝ) {bZ : ℝ} (hbZ : 0 < bZ) : Kernel ℝ ℝ :=
  let _ : IsProbabilityMeasure (laplaceMeasure mZ bZ) := isProbabilityMeasure_laplaceMeasure hbZ mZ
  Kernel.map (Kernel.id ×ₖ Kernel.const ℝ (laplaceMeasure mZ bZ)) (fun p : ℝ × ℝ ↦ p.1 + p.2)

/-- Definitional unfolding of `laplaceAdditiveKernel`. -/
lemma laplaceAdditiveKernel_def (mZ : ℝ) {bZ : ℝ} (hbZ : 0 < bZ) :
    laplaceAdditiveKernel mZ hbZ =
      Kernel.map (Kernel.id ×ₖ Kernel.const ℝ (laplaceMeasure mZ bZ))
        (fun p : ℝ × ℝ ↦ p.1 + p.2) := by rfl

/-- `laplaceAdditiveKernel mZ hbZ` is a Markov kernel. -/
instance instIsMarkovKernelLaplaceAdditiveKernel (mZ : ℝ) {bZ : ℝ} (hbZ : 0 < bZ) :
    IsMarkovKernel (laplaceAdditiveKernel mZ hbZ) := by
  have _ : IsProbabilityMeasure (laplaceMeasure mZ bZ) := isProbabilityMeasure_laplaceMeasure hbZ mZ
  rw [laplaceAdditiveKernel_def]
  exact Kernel.IsMarkovKernel.map _ (measurable_fst.add measurable_snd)

/-- Applying `laplaceAdditiveKernel mZ hbZ` at `x : ℝ` yields `laplaceMeasure (x + mZ) bZ`. -/
@[simp, grind =]
theorem laplaceAdditiveKernel_apply (mZ : ℝ) {bZ : ℝ} (hbZ : 0 < bZ) (x : ℝ) :
    laplaceAdditiveKernel mZ hbZ x = laplaceMeasure (x + mZ) bZ := by
  have _ : IsProbabilityMeasure (laplaceMeasure mZ bZ) := isProbabilityMeasure_laplaceMeasure hbZ mZ
  have hm1 : Measurable (fun p : ℝ × ℝ ↦ p.1 + p.2) := measurable_fst.add measurable_snd
  have hm2 : Measurable (fun z : ℝ ↦ (x, z)) := measurable_const.prodMk measurable_id
  rw [laplaceAdditiveKernel_def,
    Kernel.map_apply (f := fun p : ℝ × ℝ ↦ p.1 + p.2) _ hm1,
    Kernel.prod_apply, Kernel.id_apply, Kernel.const_apply, Measure.dirac_prod,
    Measure.map_map hm1 hm2]
  have hadd : (fun p : ℝ × ℝ ↦ p.1 + p.2) ∘ (fun z : ℝ ↦ (x, z)) = (· + x) :=
    funext fun z ↦ add_comm x z
  rw [hadd, laplaceMeasure_map_add_const, add_comm]

private lemma laplaceAdditiveKernel_map_add_const (mZ c : ℝ) {bZ : ℝ} (hbZ : 0 < bZ) :
    (laplaceAdditiveKernel mZ hbZ).map (· + c) = laplaceAdditiveKernel (mZ + c) hbZ := by
  ext x s hs
  rw [Kernel.map_apply _ (measurable_add_const c),
    laplaceAdditiveKernel_apply, laplaceAdditiveKernel_apply,
    laplaceMeasure_map_add_const, add_assoc]

/-- **General input-distribution noise-mean invariance for additive Laplacian noise**
(Section IV-C): for any input probability measure `μX` on `ℝ`, shifting the Laplacian noise
location from `mZ₁` to `mZ₂` leaves the mutual information $I(X; X + Z)$ unchanged. -/
theorem mutualInfo_laplaceAdditiveKernel_noiseMean_invariant (μX : Measure ℝ)
    [IsProbabilityMeasure μX] (mZ₁ mZ₂ : ℝ) {bZ : ℝ} (hbZ : 0 < bZ) :
    mutualInfo (μX ⊗ₘ laplaceAdditiveKernel mZ₁ hbZ) =
      mutualInfo (μX ⊗ₘ laplaceAdditiveKernel mZ₂ hbZ) := by
  refine le_antisymm ?_ ?_
  · have h := laplaceAdditiveKernel_map_add_const mZ₂ (mZ₁ - mZ₂) hbZ
    rw [add_sub_cancel] at h
    exact mutualInfo_compProd_le_of_map μX (measurable_add_const (mZ₁ - mZ₂)) h
  · have h := laplaceAdditiveKernel_map_add_const mZ₁ (mZ₂ - mZ₁) hbZ
    rw [add_sub_cancel] at h
    exact mutualInfo_compProd_le_of_map μX (measurable_add_const (mZ₂ - mZ₁)) h

/-- **Shift invariance of additive Laplacian channel output divergence** (Section IV-C):
translating both inputs `x₁` and `x₂` by `c : ℝ` leaves the KL divergence between output
distributions unchanged. -/
theorem klDiv_laplaceAdditiveKernel_apply_shift (mZ : ℝ) {bZ : ℝ} (hbZ : 0 < bZ)
    (x₁ x₂ c : ℝ) :
    klDiv (laplaceAdditiveKernel mZ hbZ (x₁ + c)) (laplaceAdditiveKernel mZ hbZ (x₂ + c)) =
      klDiv (laplaceAdditiveKernel mZ hbZ x₁) (laplaceAdditiveKernel mZ hbZ x₂) := by
  rw [laplaceAdditiveKernel_apply, laplaceAdditiveKernel_apply,
    laplaceAdditiveKernel_apply, laplaceAdditiveKernel_apply,
    show x₁ + c + mZ = (x₁ + mZ) + c by ring,
    show x₂ + c + mZ = (x₂ + mZ) + c by ring,
    klDiv_laplaceMeasure_shift (x₁ + mZ) (x₂ + mZ) c hbZ hbZ]

/-- **Strict antitonicity of additive Laplacian channel output divergence in noise scale**
(Section IV-C): for distinct inputs `x₁ ≠ x₂` and noise scales `0 < b₁ < b₂`, larger Laplacian
scale strictly decreases the KL divergence between output distributions. -/
theorem klDiv_laplaceAdditiveKernel_apply_strictAnti_scale (mZ : ℝ) {x₁ x₂ : ℝ} (hx : x₁ ≠ x₂)
    {b₁ b₂ : ℝ} (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb : b₁ < b₂) :
    klDiv (laplaceAdditiveKernel mZ hb₂ x₁) (laplaceAdditiveKernel mZ hb₂ x₂) <
      klDiv (laplaceAdditiveKernel mZ hb₁ x₁) (laplaceAdditiveKernel mZ hb₁ x₂) := by
  have hm : x₁ + mZ ≠ x₂ + mZ := (add_left_injective mZ).ne hx
  rw [laplaceAdditiveKernel_apply, laplaceAdditiveKernel_apply,
    laplaceAdditiveKernel_apply, laplaceAdditiveKernel_apply]
  exact klDiv_laplaceMeasure_strictAnti_scale hm hb₁ hb

end AdditiveLaplaceKernel

end Papers.arxiv_2112_09651

end
