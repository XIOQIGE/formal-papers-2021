module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Ma, Michèle Wigger, "First- and
   Second-Moment Constrained Gaussian Channels", arXiv:2102.02388 (v1),
   https://arxiv.org/abs/2102.02388. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.KullbackLeibler.ChannelCapacity
public import PaperLib.Probability.GaussianTail.MillsRatio

import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# First- and Second-Moment Constrained Additive Gaussian Channel Model

This module formalizes the additive white Gaussian noise channel model, peak, first-moment,
and second-moment input constraints, channel capacity, inactive-constraint symmetry and moment
reductions, and the exponential-polynomial normalizing integrals `zeta` for `arXiv:2102.02388v1`.

## Main declarations

* `Papers.arxiv_2102_02388.gaussianVar`: nonnegative Gaussian noise variance $\sigma^2$.
* `Papers.arxiv_2102_02388.gaussianChannelKernel`: Markov kernel
  $x \mapsto \mathcal{N}(x, \sigma^2)$
  modeling $Y = x + Z$ with $Z \sim \mathcal{N}(0, \sigma^2)$ independent of $x$.
* `Papers.arxiv_2102_02388.toReal_channelMutualInfo_gaussianChannelKernel_eq_diffEntropy`,
  `Papers.arxiv_2102_02388.mutualInfoRV_add_gaussian_eq_channelMutualInfo`,
  `Papers.arxiv_2102_02388.channelMutualInfo_gaussianChannelKernel_map_sub`: differential-entropy
  formula, random-variable mutual information bridge, and reflection symmetry.
* `Papers.arxiv_2102_02388.IsMomentConstrainedInput`,
  `Papers.arxiv_2102_02388.channelCapacity`,
  `Papers.arxiv_2102_02388.channelCapacity_eq_sSup_mutualInfoRV`: admissible input laws
  satisfying $X \in [0, A]$, $\mathbb{E}[X] \le \alpha_1 A$, $\mathbb{E}[X^2] \le \alpha_2 A^2$
  and capacity $\mathsf{C}(\alpha_1, \alpha_2, A)$.
* `Papers.arxiv_2102_02388.channelCapacity_eq_one_left`,
  `Papers.arxiv_2102_02388.channelCapacity_eq_one_right`,
  `Papers.arxiv_2102_02388.channelCapacity_eq_one_left_of_min_le`,
  `Papers.arxiv_2102_02388.channelCapacity_eq_one_right_of_min_le`: inactive-constraint
  reductions for $\alpha_1 \ge \max\{\sqrt{\alpha_2}, 1/2\}$ (and sharper $\min$ bound) and
  $\alpha_2 \ge \max\{\alpha_1, 1/2\}$ (and sharper $\min$ bound).
* `Papers.arxiv_2102_02388.zeta`, `Papers.arxiv_2102_02388.zeta_pos`,
  `Papers.arxiv_2102_02388.zeta_zero_zero`, `Papers.arxiv_2102_02388.zeta_rec_zero`,
  `Papers.arxiv_2102_02388.zeta_rec_succ`,
  `Papers.arxiv_2102_02388.zeta_zero_right`,
  `Papers.arxiv_2102_02388.div_zeta_zero_right_one`,
  `Papers.arxiv_2102_02388.div_zeta_zero_right_two`,
  `Papers.arxiv_2102_02388.zeta_zero_left`,
  `Papers.arxiv_2102_02388.div_zeta_zero_left_two_eq_iff`,
  `Papers.arxiv_2102_02388.div_zeta_zero_left_one_lt_iff`,
  `Papers.arxiv_2102_02388.div_zeta_zero_left_one_le_iff`,
  `Papers.arxiv_2102_02388.zeta_pos_right`,
  `Papers.arxiv_2102_02388.div_zeta_one_eq_iff`,
  `Papers.arxiv_2102_02388.div_zeta_two_eq_iff`: integrals
  $\zeta_i(\lambda_1, \lambda_2) = \int_0^1 y^i e^{-\lambda_1 y - \lambda_2 y^2}\,dy$,
  positivity, integration-by-parts recurrences, and closed-form $Q$-function representations.

## Source correspondence

* Section II (`\label{eq:channel}`–`\label{eq:zeta}` in `long_draft_v9_michele.tex`).

## Formalization Notes

* In `\label{eq:no1}`, the threshold is stated with $\max\{\sqrt{\alpha_2}, 1/2\}$, whereas the
  proof in Section II and Figure 1 establish the sharper threshold $\min\{\sqrt{\alpha_2}, 1/2\}$
  (which implies the $\max$ statement; both are formalized).
-/

@[expose] public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2102_02388

/-! ### Additive Gaussian noise channel kernel and mutual information -/

section GaussianChannel

/-- Nonnegative Gaussian noise variance $\sigma^2$ associated with noise scale $\sigma$. -/
def gaussianVar (σ : ℝ) : ℝ≥0 :=
  ⟨σ ^ 2, sq_nonneg σ⟩

/-- Definitional unfolding of `gaussianVar`. -/
theorem gaussianVar_def (σ : ℝ) : gaussianVar σ = ⟨σ ^ 2, sq_nonneg σ⟩ :=
  rfl

/-- Real coercion of `gaussianVar σ` is `σ ^ 2`. -/
@[simp, grind =]
theorem coe_gaussianVar (σ : ℝ) : (gaussianVar σ : ℝ) = σ ^ 2 :=
  rfl

/-- `gaussianVar σ` is nonzero if and only if `σ ≠ 0`. -/
@[simp, grind =]
theorem gaussianVar_ne_zero_iff (σ : ℝ) : gaussianVar σ ≠ 0 ↔ σ ≠ 0 := by
  simp [← NNReal.coe_ne_zero]

/-- Additive white Gaussian noise channel kernel $x \mapsto \mathcal{N}(x, \sigma^2)$. -/
noncomputable def gaussianChannelKernel (σ : ℝ) : Kernel ℝ ℝ :=
  Kernel.mk (fun x ↦ gaussianReal x (gaussianVar σ)) (by
    by_cases hv : gaussianVar σ = 0
    · simp_rw [hv, gaussianReal_zero_var]
      exact Measure.measurable_dirac
    · refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
      simp_rw [show ∀ x : ℝ, gaussianReal x (gaussianVar σ) s =
        ∫⁻ y in s, ENNReal.ofReal (gaussianPDFReal x (gaussianVar σ) y) ∂volume from fun x ↦ by
          rw [gaussianReal_of_var_ne_zero x hv, withDensity_apply _ hs]; rfl]
      have hpdf : Measurable (fun p : ℝ × ℝ ↦ gaussianPDFReal p.1 (gaussianVar σ) p.2) := by
        simp only [gaussianPDFReal_def]
        fun_prop
      exact Measurable.lintegral_prod_right' hpdf.ennreal_ofReal)

/-- Pointwise evaluation of `gaussianChannelKernel`. -/
@[simp, grind =]
theorem gaussianChannelKernel_apply (σ x : ℝ) :
    gaussianChannelKernel σ x = gaussianReal x (gaussianVar σ) :=
  rfl

instance instIsMarkovKernelGaussianChannelKernel (σ : ℝ) :
    IsMarkovKernel (gaussianChannelKernel σ) :=
  ⟨fun x ↦ by rw [gaussianChannelKernel_apply]; infer_instance⟩

/-- The output law of `gaussianChannelKernel σ` on input measure `μ` is
`μ ∗ gaussianReal 0 (gaussianVar σ)`. -/
theorem comp_gaussianChannelKernel_eq_conv (μ : Measure ℝ) (σ : ℝ) :
    gaussianChannelKernel σ ∘ₘ μ = μ ∗ gaussianReal 0 (gaussianVar σ) := by
  ext s hs
  rw [Measure.bind_apply hs (gaussianChannelKernel σ).aemeasurable, Measure.conv,
    Measure.map_apply measurable_add hs, Measure.prod_apply (measurable_add hs)]
  refine lintegral_congr fun x ↦ ?_
  rw [gaussianChannelKernel_apply,
    show gaussianReal x (gaussianVar σ) = (gaussianReal 0 (gaussianVar σ)).map (x + ·) by
      rw [gaussianReal_map_const_add, zero_add],
    Measure.map_apply (measurable_const_add x) hs]
  rfl

private def addSndMeasEquiv : ℝ × ℝ ≃ᵐ ℝ × ℝ where
  toFun p := (p.1, p.1 + p.2)
  invFun p := (p.1, p.2 - p.1)
  left_inv p := by simp
  right_inv p := by simp
  measurable_toFun := measurable_fst.prodMk (measurable_fst.add measurable_snd)
  measurable_invFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst)

private lemma compProd_gaussianChannelKernel_eq_map (μ : Measure ℝ) [SigmaFinite μ] (σ : ℝ) :
    μ ⊗ₘ gaussianChannelKernel σ =
      (μ.prod (gaussianReal 0 (gaussianVar σ))).map addSndMeasEquiv := by
  have hsymm : (μ ⊗ₘ gaussianChannelKernel σ).map addSndMeasEquiv.symm =
      μ.prod (gaussianReal 0 (gaussianVar σ)) := by
    refine (Measure.prod_eq fun s t hs ht ↦ ?_).symm
    rw [Measure.map_apply addSndMeasEquiv.symm.measurable (MeasurableSet.prod hs ht),
      Measure.compProd_apply (addSndMeasEquiv.symm.measurable (MeasurableSet.prod hs ht))]
    have hind : ∀ x : ℝ,
        gaussianChannelKernel σ x (Prod.mk x ⁻¹' (addSndMeasEquiv.symm ⁻¹' (s ×ˢ t))) =
          s.indicator (fun _ ↦ gaussianReal 0 (gaussianVar σ) t) x := by
      intro x
      by_cases hx : x ∈ s
      · rw [Set.indicator_of_mem hx, gaussianChannelKernel_apply,
          show gaussianReal x (gaussianVar σ) = (gaussianReal 0 (gaussianVar σ)).map (x + ·) by
            rw [gaussianReal_map_const_add, zero_add],
          Measure.map_apply (measurable_const_add x)]
        · congr 1
          ext z
          simp [addSndMeasEquiv, hx]
        · exact (addSndMeasEquiv.symm.measurable (MeasurableSet.prod hs ht)).preimage
            measurable_prodMk_left
      · rw [Set.indicator_of_notMem hx]
        have hempty : Prod.mk x ⁻¹' (addSndMeasEquiv.symm ⁻¹' (s ×ˢ t)) = ∅ := by
          ext y
          simp [addSndMeasEquiv, hx]
        rw [hempty, measure_empty]
    simp_rw [hind]
    rw [lintegral_indicator hs, lintegral_const, Measure.restrict_apply_univ, mul_comm]
  have hid : ((addSndMeasEquiv : ℝ × ℝ → ℝ × ℝ) ∘ addSndMeasEquiv.symm) = id := by
    ext p <;> simp [addSndMeasEquiv]
  rw [← hsymm, Measure.map_map addSndMeasEquiv.measurable addSndMeasEquiv.symm.measurable,
    hid, Measure.map_id]

/-- Mutual information of `(X, X + Z)` equals
`channelMutualInfo (P.map X) (gaussianChannelKernel σ)` when `X` and `Z` are independent and
`Z ∼ N(0, σ²)`. -/
theorem mutualInfoRV_add_gaussian_eq_channelMutualInfo {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → ℝ} {σ : ℝ}
    (hX : AEMeasurable X P) (hXZ : IndepFun X Z P)
    (hZ : HasLaw Z (gaussianReal 0 (gaussianVar σ)) P) :
    mutualInfoRV X (fun ω ↦ X ω + Z ω) P =
      channelMutualInfo (P.map X) (gaussianChannelKernel σ) := by
  have hjoint : P.map (fun ω ↦ (X ω, Z ω)) =
      (P.map X).prod (gaussianReal 0 (gaussianVar σ)) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX hZ.aemeasurable).mp hXZ, hZ.map_eq]
  have hcomp : P.map (fun ω ↦ (X ω, X ω + Z ω)) =
      (P.map (fun ω ↦ (X ω, Z ω))).map addSndMeasEquiv := by
    have hfun : (fun ω ↦ (X ω, X ω + Z ω)) = addSndMeasEquiv ∘ fun ω ↦ (X ω, Z ω) := rfl
    ext s hs
    rw [hfun, Measure.map_apply addSndMeasEquiv.measurable hs,
      Measure.map_apply_of_aemeasurable (hX.prodMk hZ.aemeasurable)
        (addSndMeasEquiv.measurable hs),
      Measure.map_apply_of_aemeasurable
        (addSndMeasEquiv.measurable.comp_aemeasurable (hX.prodMk hZ.aemeasurable)) hs]
    rfl
  rw [mutualInfoRV_def, channelMutualInfo_def, hcomp, hjoint,
    ← compProd_gaussianChannelKernel_eq_map (P.map X) σ]

private lemma mutualInfo_map_prodMap {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (ρ : Measure (α × β)) [IsProbabilityMeasure ρ]
    (e₁ : α ≃ᵐ γ) (e₂ : β ≃ᵐ δ) :
    mutualInfo (ρ.map (Prod.map e₁ e₂)) = mutualInfo ρ := by
  let e : α × β ≃ᵐ γ × δ := e₁.prodCongr e₂
  have hmap_e : ρ.map (Prod.map e₁ e₂) = ρ.map e := rfl
  have hprod_e : (ρ.fst.prod ρ.snd).map (Prod.map e₁ e₂) = (ρ.fst.prod ρ.snd).map e := rfl
  have hfst : (ρ.map e).fst = ρ.fst.map e₁ := by
    ext s hs
    rw [Measure.fst_apply hs, Measure.map_apply e.measurable (measurable_fst hs),
      Measure.map_apply e₁.measurable hs, Measure.fst_apply (e₁.measurable hs)]
    rfl
  have hsnd : (ρ.map e).snd = ρ.snd.map e₂ := by
    ext t ht
    rw [Measure.snd_apply ht, Measure.map_apply e.measurable (measurable_snd ht),
      Measure.map_apply e₂.measurable ht, Measure.snd_apply (e₂.measurable ht)]
    rfl
  rw [hmap_e, mutualInfo_def, mutualInfo_def, hfst, hsnd,
    Measure.map_prod_map ρ.fst ρ.snd e₁.measurable e₂.measurable, hprod_e]
  refine le_antisymm (klDiv_map_le _ _ e.measurable) ?_
  have hback := klDiv_map_le (ρ.map e) ((ρ.fst.prod ρ.snd).map e) e.symm.measurable
  have h1 : (ρ.map e).map e.symm = ρ := by
    rw [Measure.map_map e.symm.measurable e.measurable]
    simp
  have h2 : ((ρ.fst.prod ρ.snd).map e).map e.symm = ρ.fst.prod ρ.snd := by
    rw [Measure.map_map e.symm.measurable e.measurable]
    simp
  rwa [h1, h2] at hback

/-- Reflection invariance of channel mutual information across `gaussianChannelKernel σ`:
mapping the input law by `x ↦ A - x` preserves `channelMutualInfo`. -/
theorem channelMutualInfo_gaussianChannelKernel_map_sub (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (σ A : ℝ) :
    channelMutualInfo (μ.map (fun x ↦ A - x)) (gaussianChannelKernel σ) =
      channelMutualInfo μ (gaussianChannelKernel σ) := by
  let e : ℝ ≃ᵐ ℝ :=
    (MeasurableEquiv.neg ℝ).trans (MeasurableEquiv.addLeft A)
  have he : (e : ℝ → ℝ) = fun x ↦ A - x := funext fun x ↦ sub_eq_add_neg A x
  have hsymm_gauss : (gaussianReal 0 (gaussianVar σ)).map Neg.neg =
      gaussianReal 0 (gaussianVar σ) := by
    simpa using gaussianReal_map_neg (μ := 0) (v := gaussianVar σ)
  have hprod : ((μ.map e).prod (gaussianReal 0 (gaussianVar σ))) =
      (μ.prod (gaussianReal 0 (gaussianVar σ))).map (Prod.map e Neg.neg) := by
    conv_lhs => rw [← hsymm_gauss]
    exact Measure.map_prod_map μ (gaussianReal 0 (gaussianVar σ)) e.measurable measurable_neg
  have hcomm : (addSndMeasEquiv : ℝ × ℝ → ℝ × ℝ) ∘ Prod.map e Neg.neg =
      Prod.map e e ∘ addSndMeasEquiv := by
    ext ⟨x, z⟩
    · simp [addSndMeasEquiv, he]
    · simp [addSndMeasEquiv, he]; ring
  rw [← he, channelMutualInfo_def, channelMutualInfo_def,
    compProd_gaussianChannelKernel_eq_map (μ.map e) σ,
    compProd_gaussianChannelKernel_eq_map μ σ, hprod,
    Measure.map_map addSndMeasEquiv.measurable (e.measurable.prodMap measurable_neg), hcomm,
    ← Measure.map_map (e.measurable.prodMap e.measurable) addSndMeasEquiv.measurable]
  exact mutualInfo_map_prodMap _ e e

private lemma memLp_id_two_conv_gaussian (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (v : ℝ≥0) :
    MemLp id 2 (μ ∗ gaussianReal 0 v) := by
  have hfst : MemLp (fun p : ℝ × ℝ ↦ p.1) 2 (μ.prod (gaussianReal 0 v)) :=
    h2.comp_measurePreserving measurePreserving_fst
  have hsnd : MemLp (fun p : ℝ × ℝ ↦ p.2) 2 (μ.prod (gaussianReal 0 v)) :=
    (memLp_id_gaussianReal (μ := 0) (v := v) 2).comp_measurePreserving measurePreserving_snd
  rw [Measure.conv, memLp_map_measure_iff aestronglyMeasurable_id measurable_add.aemeasurable]
  exact hfst.add hsnd

private lemma integral_sq_conv_gaussian (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h2 : MemLp id 2 μ) (v : ℝ≥0) :
    ∫ y, y ^ 2 ∂(μ ∗ gaussianReal 0 v) = (∫ x, x ^ 2 ∂μ) + (v : ℝ) := by
  have hx1 : Integrable (fun x : ℝ ↦ x) μ := h2.integrable one_le_two
  have hx2 : Integrable (fun x : ℝ ↦ x ^ 2) μ := h2.integrable_sq
  have hz1 : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable one_le_two
  have hz2 : Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 v) :=
    (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq
  have hfx2 : Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2 * 1) (μ.prod (gaussianReal 0 v)) := by
    simpa using hx2.mul_prod (integrable_const (1 : ℝ))
  have hfz2 : Integrable (fun p : ℝ × ℝ ↦ (1 : ℝ) * p.2 ^ 2) (μ.prod (gaussianReal 0 v)) := by
    simpa using (integrable_const (1 : ℝ)).mul_prod hz2
  have hcross : Integrable (fun p : ℝ × ℝ ↦ 2 * (p.1 * p.2)) (μ.prod (gaussianReal 0 v)) :=
    (hx1.mul_prod hz1).const_mul 2
  rw [Measure.conv, integral_map measurable_add.aemeasurable (by fun_prop)]
  simp_rw [show ∀ p : ℝ × ℝ, (p.1 + p.2) ^ 2 =
    (p.1 ^ 2 * 1 + 1 * p.2 ^ 2) + 2 * (p.1 * p.2) from fun p ↦ by ring]
  rw [integral_add (f := fun p : ℝ × ℝ ↦ p.1 ^ 2 * 1 + 1 * p.2 ^ 2)
      (g := fun p : ℝ × ℝ ↦ 2 * (p.1 * p.2)) (hfx2.add hfz2) hcross,
    integral_add (f := fun p : ℝ × ℝ ↦ p.1 ^ 2 * 1) (g := fun p : ℝ × ℝ ↦ 1 * p.2 ^ 2)
      hfx2 hfz2,
    integral_prod_mul (f := fun x : ℝ ↦ x ^ 2) (g := fun _ : ℝ ↦ (1 : ℝ)),
    integral_prod_mul (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun z : ℝ ↦ z ^ 2),
    integral_const_mul, integral_prod_mul (f := fun x : ℝ ↦ x) (g := fun z : ℝ ↦ z),
    integral_id_gaussianReal, TauCeti.Probability.integral_sq_gaussianReal]
  simp

/-- Exact channel mutual information identity in terms of output differential entropy for
square-integrable inputs and positive noise scale `σ > 0`. -/
theorem toReal_channelMutualInfo_gaussianChannelKernel_eq_diffEntropy (μ : Measure ℝ)
    [IsProbabilityMeasure μ] (h2 : MemLp id 2 μ) {σ : ℝ} (hσ : 0 < σ) :
    channelMutualInfo μ (gaussianChannelKernel σ) ≠ ⊤ ∧
      diffEntropy (μ ∗ gaussianReal 0 (gaussianVar σ)) ≠ ⊤ ∧
      diffEntropy (μ ∗ gaussianReal 0 (gaussianVar σ)) ≠ ⊥ ∧
      (channelMutualInfo μ (gaussianChannelKernel σ)).toReal =
        (diffEntropy (μ ∗ gaussianReal 0 (gaussianVar σ))).toReal -
          2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * σ ^ 2) := by
  set v : ℝ≥0 := gaussianVar σ
  have hv : v ≠ 0 := (gaussianVar_ne_zero_iff σ).mpr hσ.ne'
  have hv_pos : (0 : ℝ) < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hgolden := channelMutualInfo_add_klDiv_comp μ (gaussianChannelKernel σ) (gaussianReal 0 v)
  rw [comp_gaussianChannelKernel_eq_conv] at hgolden
  have hkl_rhs : ∫⁻ x, klDiv (gaussianChannelKernel σ x) (gaussianReal 0 v) ∂μ =
      ENNReal.ofReal ((∫ x, x ^ 2 ∂μ) / (2 * (v : ℝ))) := by
    have hkern : ∀ x : ℝ, klDiv (gaussianChannelKernel σ x) (gaussianReal 0 v) =
        ENNReal.ofReal (x ^ 2 / (2 * (v : ℝ))) := fun x ↦ by
      rw [gaussianChannelKernel_apply, klDiv_gaussianReal_same_var x 0 hv, sub_zero]
    simp_rw [hkern]
    have hint_div : Integrable (fun x : ℝ ↦ x ^ 2 / (2 * (v : ℝ))) μ :=
      h2.integrable_sq.div_const (2 * (v : ℝ))
    rw [← ofReal_integral_eq_lintegral_ofReal hint_div
      (ae_of_all _ fun x ↦ div_nonneg (sq_nonneg x) (by positivity)), integral_div]
  rw [hkl_rhs] at hgolden
  have hmi_ne_top : channelMutualInfo μ (gaussianChannelKernel σ) ≠ ⊤ := by
    intro htop
    rw [htop, top_add] at hgolden
    exact ENNReal.ofReal_ne_top hgolden.symm
  have hkl_ne_top : klDiv (μ ∗ gaussianReal 0 v) (gaussianReal 0 v) ≠ ⊤ := by
    intro htop
    rw [htop, add_top] at hgolden
    exact ENNReal.ofReal_ne_top hgolden.symm
  have hbridge := klDiv_gaussianReal_eq_neg_diffEntropy_add
    (memLp_id_two_conv_gaussian μ h2 v) 0 hv
  simp_rw [sub_zero] at hbridge
  rw [integral_sq_conv_gaussian μ h2 v] at hbridge
  have hdiff_ne_top : diffEntropy (μ ∗ gaussianReal 0 v) ≠ ⊤ :=
    diffEntropy_ne_top_of_memLp_two (memLp_id_two_conv_gaussian μ h2 v)
  have hdiff_ne_bot : diffEntropy (μ ∗ gaussianReal 0 v) ≠ ⊥ := by
    intro hbot
    rw [hbot] at hbridge
    have htop : (klDiv (μ ∗ gaussianReal 0 v) (gaussianReal 0 v) : EReal) = ⊤ := by
      rw [hbridge]
      exact EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)
    exact hkl_ne_top (EReal.coe_ennreal_eq_top_iff.mp htop)
  set c_rem : ℝ := (2 * (v : ℝ))⁻¹ * ((∫ x, x ^ 2 ∂μ) + (v : ℝ)) +
    2⁻¹ * Real.log (2 * Real.pi * (v : ℝ))
  have hdiff_real : (diffEntropy (μ ∗ gaussianReal 0 v)).toReal =
      c_rem - (klDiv (μ ∗ gaussianReal 0 v) (gaussianReal 0 v)).toReal := by
    have hb := hbridge
    rw [← EReal.coe_toReal hdiff_ne_top hdiff_ne_bot, ← EReal.coe_ennreal_toReal hkl_ne_top,
      ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hb
    linarith
  refine ⟨hmi_ne_top, hdiff_ne_top, hdiff_ne_bot, ?_⟩
  have hsum_real : (channelMutualInfo μ (gaussianChannelKernel σ)).toReal +
      (klDiv (μ ∗ gaussianReal 0 v) (gaussianReal 0 v)).toReal =
      (∫ x, x ^ 2 ∂μ) / (2 * (v : ℝ)) := by
    have hto := congrArg ENNReal.toReal hgolden
    rw [ENNReal.toReal_add hmi_ne_top hkl_ne_top,
      ENNReal.toReal_ofReal
        (div_nonneg (integral_nonneg fun x ↦ sq_nonneg x) (by positivity))] at hto
    exact hto
  have hlog_eq : 2⁻¹ * Real.log (2 * Real.pi * Real.exp 1 * σ ^ 2) =
      2⁻¹ * Real.log (2 * Real.pi * (v : ℝ)) + 2⁻¹ := by
    have hv_eq : (v : ℝ) = σ ^ 2 := rfl
    rw [hv_eq, show 2 * Real.pi * Real.exp 1 * σ ^ 2 = (2 * Real.pi * σ ^ 2) * Real.exp 1 by ring,
      Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    ring
  dsimp only [c_rem] at hdiff_real
  have hv_ne : (v : ℝ) ≠ 0 := hv_pos.ne'
  rw [hlog_eq]
  have halg : (2 * (v : ℝ))⁻¹ * ((∫ x, x ^ 2 ∂μ) + (v : ℝ)) =
      (∫ x, x ^ 2 ∂μ) / (2 * (v : ℝ)) + 2⁻¹ := by
    field_simp [hv_ne]
  linarith

end GaussianChannel

/-! ### Moment-constrained input laws, channel capacity, and inactive-constraint reductions -/

section Capacity

/-- A Borel probability measure `μ` on `ℝ` satisfies the peak constraint `X ∈ [0, A]`,
normalized first-moment constraint `E[X] ≤ α₁ A`, and normalized second-moment constraint
`E[X²] ≤ α₂ A²`. -/
def IsMomentConstrainedInput (μ : Measure ℝ) (α₁ α₂ A : ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ Set.Icc 0 A) ∧
    (∫ x, x ∂μ ≤ α₁ * A) ∧ (∫ x, x ^ 2 ∂μ ≤ α₂ * A ^ 2)

/-- Unfolding lemma for `IsMomentConstrainedInput`. -/
@[simp, grind =]
theorem isMomentConstrainedInput_iff (μ : Measure ℝ) (α₁ α₂ A : ℝ) :
    IsMomentConstrainedInput μ α₁ α₂ A ↔
      IsProbabilityMeasure μ ∧ (∀ᵐ x ∂μ, x ∈ Set.Icc 0 A) ∧
        (∫ x, x ∂μ ≤ α₁ * A) ∧ (∫ x, x ^ 2 ∂μ ≤ α₂ * A ^ 2) :=
  Iff.rfl

theorem IsMomentConstrainedInput.isProbabilityMeasure {μ : Measure ℝ} {α₁ α₂ A : ℝ}
    (h : IsMomentConstrainedInput μ α₁ α₂ A) : IsProbabilityMeasure μ :=
  h.1

theorem IsMomentConstrainedInput.ae_mem_Icc {μ : Measure ℝ} {α₁ α₂ A : ℝ}
    (h : IsMomentConstrainedInput μ α₁ α₂ A) : ∀ᵐ x ∂μ, x ∈ Set.Icc 0 A :=
  h.2.1

theorem IsMomentConstrainedInput.integral_id_le {μ : Measure ℝ} {α₁ α₂ A : ℝ}
    (h : IsMomentConstrainedInput μ α₁ α₂ A) : ∫ x, x ∂μ ≤ α₁ * A :=
  h.2.2.1

theorem IsMomentConstrainedInput.integral_sq_le {μ : Measure ℝ} {α₁ α₂ A : ℝ}
    (h : IsMomentConstrainedInput μ α₁ α₂ A) : ∫ x, x ^ 2 ∂μ ≤ α₂ * A ^ 2 :=
  h.2.2.2

theorem IsMomentConstrainedInput.memLp_two {μ : Measure ℝ} {α₁ α₂ A : ℝ} (_hA : 0 ≤ A)
    (h : IsMomentConstrainedInput μ α₁ α₂ A) : MemLp id 2 μ := by
  let _ := h.isProbabilityMeasure
  refine MemLp.of_bound aestronglyMeasurable_id A (h.ae_mem_Icc.mono fun x hx ↦ ?_)
  rw [id_eq, Real.norm_of_nonneg hx.1]
  exact hx.2

theorem IsMomentConstrainedInput.integrable_id {μ : Measure ℝ} {α₁ α₂ A : ℝ} (hA : 0 ≤ A)
    (h : IsMomentConstrainedInput μ α₁ α₂ A) : Integrable (fun x : ℝ ↦ x) μ := by
  let _ := h.isProbabilityMeasure
  exact (h.memLp_two hA).integrable one_le_two

theorem IsMomentConstrainedInput.integrable_sq {μ : Measure ℝ} {α₁ α₂ A : ℝ} (hA : 0 ≤ A)
    (h : IsMomentConstrainedInput μ α₁ α₂ A) : Integrable (fun x : ℝ ↦ x ^ 2) μ := by
  let _ := h.isProbabilityMeasure
  exact (h.memLp_two hA).integrable_sq

theorem IsMomentConstrainedInput.integral_id_nonneg {μ : Measure ℝ} {α₁ α₂ A : ℝ}
    (h : IsMomentConstrainedInput μ α₁ α₂ A) : 0 ≤ ∫ x, x ∂μ :=
  integral_nonneg_of_ae (h.ae_mem_Icc.mono fun _ hx ↦ hx.1)

theorem IsMomentConstrainedInput.integral_sq_nonneg {μ : Measure ℝ} :
    0 ≤ ∫ x, x ^ 2 ∂μ :=
  integral_nonneg fun x ↦ sq_nonneg x

theorem IsMomentConstrainedInput.integral_id_le_peak {μ : Measure ℝ} {α₁ α₂ A : ℝ} (hA : 0 ≤ A)
    (h : IsMomentConstrainedInput μ α₁ α₂ A) : ∫ x, x ∂μ ≤ A := by
  let _ := h.isProbabilityMeasure
  calc ∫ x, x ∂μ ≤ ∫ _, A ∂μ :=
        integral_mono_ae (h.integrable_id hA) (integrable_const A)
          (h.ae_mem_Icc.mono fun _ hx ↦ hx.2)
    _ = A := by simp

theorem IsMomentConstrainedInput.integral_sq_le_mul_integral_id {μ : Measure ℝ} {α₁ α₂ A : ℝ}
    (hA : 0 ≤ A) (h : IsMomentConstrainedInput μ α₁ α₂ A) :
    ∫ x, x ^ 2 ∂μ ≤ A * ∫ x, x ∂μ := by
  rw [← integral_const_mul]
  refine integral_mono_ae (h.integrable_sq hA) ((h.integrable_id hA).const_mul A)
    (h.ae_mem_Icc.mono fun x hx ↦ ?_)
  nlinarith [hx.1, hx.2]

theorem IsMomentConstrainedInput.sq_integral_id_le_integral_sq {μ : Measure ℝ} {α₁ α₂ A : ℝ}
    (hA : 0 ≤ A) (h : IsMomentConstrainedInput μ α₁ α₂ A) :
    (∫ x, x ∂μ) ^ 2 ≤ ∫ x, x ^ 2 ∂μ := by
  let _ := h.isProbabilityMeasure
  have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (h.memLp_two hA) (memLp_const (1 : ℝ))
  simpa using hcs

theorem isMomentConstrainedInput_dirac_zero {α₁ α₂ A : ℝ}
    (hA : 0 ≤ A) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) :
    IsMomentConstrainedInput (Measure.dirac 0) α₁ α₂ A := by
  refine ⟨inferInstance, ?_, ?_, ?_⟩
  · simp only [mem_Icc]
    rw [ae_dirac_iff measurableSet_Icc]
    exact ⟨le_rfl, hA⟩
  · simp [mul_nonneg hα₁ hA]
  · simp [mul_nonneg hα₂ (sq_nonneg A)]

theorem IsMomentConstrainedInput.mono {μ : Measure ℝ} {α₁ α₂ β₁ β₂ A : ℝ}
    (hA : 0 ≤ A) (h1 : α₁ ≤ β₁) (h2 : α₂ ≤ β₂)
    (h : IsMomentConstrainedInput μ α₁ α₂ A) :
    IsMomentConstrainedInput μ β₁ β₂ A :=
  ⟨h.isProbabilityMeasure, h.ae_mem_Icc,
    h.integral_id_le.trans (mul_le_mul_of_nonneg_right h1 hA),
    h.integral_sq_le.trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg A))⟩

private lemma isProbabilityMeasure_map_of_aemeasurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β}
    (hf : AEMeasurable f μ) : IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

theorem IsMomentConstrainedInput.map_sub {μ : Measure ℝ} {α₁ α₂ A : ℝ} (hA : 0 ≤ A)
    (h : IsMomentConstrainedInput μ α₁ α₂ A) (hmean : A / 2 ≤ ∫ x, x ∂μ) :
    IsMomentConstrainedInput (μ.map (fun x ↦ A - x)) (1 / 2) α₂ A := by
  let _ := h.isProbabilityMeasure
  have hmeas : Measurable (fun x : ℝ ↦ A - x) := measurable_const_sub A
  have hprob : IsProbabilityMeasure (μ.map (fun x ↦ A - x)) :=
    isProbabilityMeasure_map_of_aemeasurable μ hmeas.aemeasurable
  refine ⟨hprob, ?_, ?_, ?_⟩
  · simp only [mem_Icc]
    rw [ae_map_iff hmeas.aemeasurable measurableSet_Icc]
    exact h.ae_mem_Icc.mono fun x hx ↦ ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · rw [integral_map hmeas.aemeasurable (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x) _),
      integral_sub (integrable_const A) (h.integrable_id hA)]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
    linarith
  · rw [integral_map hmeas.aemeasurable (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) _)]
    simp_rw [show ∀ x : ℝ, (A - x) ^ 2 = (A ^ 2 - 2 * A * x) + x ^ 2 from fun x ↦ by ring]
    rw [integral_add (f := fun x : ℝ ↦ A ^ 2 - 2 * A * x) (g := fun x : ℝ ↦ x ^ 2)
        ((integrable_const _).sub ((h.integrable_id hA).const_mul _)) (h.integrable_sq hA),
      integral_sub (f := fun _ : ℝ ↦ A ^ 2) (g := fun x : ℝ ↦ 2 * A * x)
        (integrable_const _) ((h.integrable_id hA).const_mul _),
      integral_const, probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
    have hsq := h.integral_sq_le
    nlinarith

/-- Channel capacity $\mathsf{C}(\alpha_1, \alpha_2, A)$ of the additive Gaussian noise channel
$Y = X + Z$ with $Z \sim \mathcal{N}(0, \sigma^2)$ under peak constraint $X \in [0, A]$,
normalized first-moment constraint $\mathbb{E}[X] \le \alpha_1 A$, and normalized second-moment
constraint $\mathbb{E}[X^2] \le \alpha_2 A^2$. -/
noncomputable def channelCapacity (σ α₁ α₂ A : ℝ) : ℝ :=
  sSup { r : ℝ | ∃ μ : Measure ℝ, IsMomentConstrainedInput μ α₁ α₂ A ∧
    r = (channelMutualInfo μ (gaussianChannelKernel σ)).toReal }

/-- Definitional unfolding of `channelCapacity`. -/
theorem channelCapacity_def (σ α₁ α₂ A : ℝ) :
    channelCapacity σ α₁ α₂ A =
      sSup { r : ℝ | ∃ μ : Measure ℝ, IsMomentConstrainedInput μ α₁ α₂ A ∧
        r = (channelMutualInfo μ (gaussianChannelKernel σ)).toReal } :=
  rfl

private lemma toReal_channelMutualInfo_le_sq_div {μ : Measure ℝ} {α₁ α₂ A σ : ℝ}
    (hA : 0 ≤ A) (hσ : 0 < σ) (h : IsMomentConstrainedInput μ α₁ α₂ A) :
    (channelMutualInfo μ (gaussianChannelKernel σ)).toReal ≤ A ^ 2 / (2 * σ ^ 2) := by
  let _ := h.isProbabilityMeasure
  have hv : gaussianVar σ ≠ 0 := (gaussianVar_ne_zero_iff σ).mpr hσ.ne'
  have hle := channelMutualInfo_le_lintegral_klDiv μ (gaussianChannelKernel σ)
    (gaussianReal 0 (gaussianVar σ))
  have hpt : ∀ᵐ x ∂μ, klDiv (gaussianChannelKernel σ x) (gaussianReal 0 (gaussianVar σ)) ≤
      ENNReal.ofReal (A ^ 2 / (2 * σ ^ 2)) := by
    filter_upwards [h.ae_mem_Icc] with x hx
    rw [gaussianChannelKernel_apply, klDiv_gaussianReal_same_var x 0 hv, sub_zero, coe_gaussianVar]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
      (sq_le_sq' (by linarith [hx.1]) hx.2) (by positivity))
  have hbound : channelMutualInfo μ (gaussianChannelKernel σ) ≤
      ENNReal.ofReal (A ^ 2 / (2 * σ ^ 2)) :=
    hle.trans ((lintegral_mono_ae hpt).trans_eq (by simp))
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hbound

private lemma channelCapacity_set_nonempty {σ α₁ α₂ A : ℝ}
    (hA : 0 ≤ A) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) :
    { r : ℝ | ∃ μ : Measure ℝ, IsMomentConstrainedInput μ α₁ α₂ A ∧
      r = (channelMutualInfo μ (gaussianChannelKernel σ)).toReal }.Nonempty :=
  ⟨0, Measure.dirac 0, isMomentConstrainedInput_dirac_zero hA hα₁ hα₂, by simp⟩

private lemma channelCapacity_set_bddAbove {σ α₁ α₂ A : ℝ} (hA : 0 ≤ A) (hσ : 0 < σ) :
    BddAbove { r : ℝ | ∃ μ : Measure ℝ, IsMomentConstrainedInput μ α₁ α₂ A ∧
      r = (channelMutualInfo μ (gaussianChannelKernel σ)).toReal } :=
  ⟨A ^ 2 / (2 * σ ^ 2), fun _ ⟨_, hμ, hr⟩ ↦ hr ▸ toReal_channelMutualInfo_le_sq_div hA hσ hμ⟩

/-- Any moment-constrained input law `μ` achieves mutual information at most
`channelCapacity σ α₁ α₂ A`. -/
theorem toReal_channelMutualInfo_le_channelCapacity {μ : Measure ℝ} {σ α₁ α₂ A : ℝ}
    (hA : 0 ≤ A) (hσ : 0 < σ) (h : IsMomentConstrainedInput μ α₁ α₂ A) :
    (channelMutualInfo μ (gaussianChannelKernel σ)).toReal ≤ channelCapacity σ α₁ α₂ A :=
  le_csSup (channelCapacity_set_bddAbove hA hσ) ⟨μ, h, rfl⟩

/-- Upper bound criterion for `channelCapacity σ α₁ α₂ A`. -/
theorem channelCapacity_le {σ α₁ α₂ A B : ℝ}
    (hA : 0 ≤ A) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    (h : ∀ μ : Measure ℝ, IsMomentConstrainedInput μ α₁ α₂ A →
      (channelMutualInfo μ (gaussianChannelKernel σ)).toReal ≤ B) :
    channelCapacity σ α₁ α₂ A ≤ B :=
  csSup_le (channelCapacity_set_nonempty hA hα₁ hα₂) fun _ ⟨μ, hμ, hr⟩ ↦ hr ▸ h μ hμ

/-- Channel capacity is nonnegative for `0 ≤ A`, `0 < σ`, `0 ≤ α₁`, `0 ≤ α₂`. -/
theorem channelCapacity_nonneg {σ α₁ α₂ A : ℝ}
    (hA : 0 ≤ A) (hσ : 0 < σ) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) :
    0 ≤ channelCapacity σ α₁ α₂ A :=
  ENNReal.toReal_nonneg.trans
    (toReal_channelMutualInfo_le_channelCapacity hA hσ
      (isMomentConstrainedInput_dirac_zero hA hα₁ hα₂))

/-- Universal second-moment upper bound `channelCapacity σ α₁ α₂ A ≤ A ^ 2 / (2 * σ ^ 2)`. -/
theorem channelCapacity_le_sq_div {σ α₁ α₂ A : ℝ}
    (hA : 0 ≤ A) (hσ : 0 < σ) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) :
    channelCapacity σ α₁ α₂ A ≤ A ^ 2 / (2 * σ ^ 2) :=
  channelCapacity_le hA hα₁ hα₂ fun _ hμ ↦ toReal_channelMutualInfo_le_sq_div hA hσ hμ

/-- Any random variable `X` on a probability space `(Ω, P)` independent of `Z ∼ N(0, σ²)`
satisfying the peak, first-moment, and second-moment constraints has mutual information at most
`channelCapacity σ α₁ α₂ A`. -/
theorem mutualInfoRV_add_gaussian_le_channelCapacity {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → ℝ} {σ α₁ α₂ A : ℝ}
    (hA : 0 ≤ A) (hσ : 0 < σ)
    (hX : AEMeasurable X P) (hXZ : IndepFun X Z P)
    (hZ : HasLaw Z (gaussianReal 0 (gaussianVar σ)) P)
    (hpeak : ∀ᵐ ω ∂P, X ω ∈ Set.Icc 0 A)
    (hmean : ∫ ω, X ω ∂P ≤ α₁ * A)
    (hsec : ∫ ω, (X ω) ^ 2 ∂P ≤ α₂ * A ^ 2) :
    (mutualInfoRV X (fun ω ↦ X ω + Z ω) P).toReal ≤ channelCapacity σ α₁ α₂ A := by
  have hprob : IsProbabilityMeasure (P.map X) := isProbabilityMeasure_map_of_aemeasurable P hX
  have hadm : IsMomentConstrainedInput (P.map X) α₁ α₂ A := by
    refine ⟨hprob, ?_, ?_, ?_⟩
    · simp only [mem_Icc]
      rw [ae_map_iff hX measurableSet_Icc]
      exact hpeak
    · rw [integral_map hX (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x) _)]
      exact hmean
    · rw [integral_map hX (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) _)]
      exact hsec
  rw [mutualInfoRV_add_gaussian_eq_channelMutualInfo hX hXZ hZ]
  exact toReal_channelMutualInfo_le_channelCapacity hA hσ hadm

private lemma indepFun_prod_fst_snd (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] :
    IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd (μ.prod ν) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable,
    Measure.map_fst_prod, Measure.map_snd_prod, measure_univ, measure_univ, one_smul, one_smul]
  have hid : (fun ω : ℝ × ℝ ↦ (ω.1, ω.2)) = id := rfl
  simp [hid]

/-- `channelCapacity σ α₁ α₂ A` equals the supremum of `(mutualInfoRV X (X + Z) P).toReal`
over all probability spaces and constrained random variables `X` with independent `Z ∼ N(0, σ²)`. -/
theorem channelCapacity_eq_sSup_mutualInfoRV {σ α₁ α₂ A : ℝ}
    (hA : 0 ≤ A) (hσ : 0 < σ) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) :
    channelCapacity σ α₁ α₂ A =
      sSup { r : ℝ | ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ),
        let P : Measure (ℝ × ℝ) := μ.prod (gaussianReal 0 (gaussianVar σ))
        (∀ᵐ ω ∂P, ω.1 ∈ Set.Icc 0 A) ∧
        (∫ ω, ω.1 ∂P ≤ α₁ * A) ∧
        (∫ ω, ω.1 ^ 2 ∂P ≤ α₂ * A ^ 2) ∧
        r = (mutualInfoRV Prod.fst (fun ω : ℝ × ℝ ↦ ω.1 + ω.2) P).toReal } := by
  apply le_antisymm
  · refine channelCapacity_le hA hα₁ hα₂ fun μ hμ ↦ ?_
    let _ := hμ.isProbabilityMeasure
    let P : Measure (ℝ × ℝ) := μ.prod (gaussianReal 0 (gaussianVar σ))
    have hpeak : ∀ᵐ ω ∂P, ω.1 ∈ Set.Icc 0 A :=
      measurePreserving_fst.quasiMeasurePreserving.ae hμ.ae_mem_Icc
    have hmean : ∫ ω, ω.1 ∂P ≤ α₁ * A := by
      have hm : ∫ ω, ω.1 ∂P = ∫ x, x ∂(P.map Prod.fst) :=
        (integral_map (μ := P) measurable_fst.aemeasurable
          (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x) _)).symm
      rw [hm, Measure.map_fst_prod, measure_univ, one_smul]
      exact hμ.integral_id_le
    have hsec : ∫ ω, ω.1 ^ 2 ∂P ≤ α₂ * A ^ 2 := by
      have hs : ∫ ω, ω.1 ^ 2 ∂P = ∫ x, x ^ 2 ∂(P.map Prod.fst) :=
        (integral_map (μ := P) measurable_fst.aemeasurable
          (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) _)).symm
      rw [hs, Measure.map_fst_prod, measure_univ, one_smul]
      exact hμ.integral_sq_le
    have hlaw : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianReal 0 (gaussianVar σ)) P :=
      ⟨measurable_snd.aemeasurable, by simp [P]⟩
    have hmi : mutualInfoRV Prod.fst (fun ω : ℝ × ℝ ↦ ω.1 + ω.2) P =
        channelMutualInfo μ (gaussianChannelKernel σ) := by
      rw [mutualInfoRV_add_gaussian_eq_channelMutualInfo measurable_fst.aemeasurable
        (indepFun_prod_fst_snd μ (gaussianReal 0 (gaussianVar σ))) hlaw]
      simp
    refine le_csSup ?_ ⟨μ, hμ.isProbabilityMeasure, hpeak, hmean, hsec,
      congrArg ENNReal.toReal hmi.symm⟩
    refine ⟨A ^ 2 / (2 * σ ^ 2), fun r ⟨μ', hprob', hp', hm', hs', hr'⟩ ↦ ?_⟩
    rw [hr']
    exact (mutualInfoRV_add_gaussian_le_channelCapacity hA hσ measurable_fst.aemeasurable
      (indepFun_prod_fst_snd μ' (gaussianReal 0 (gaussianVar σ)))
      ⟨measurable_snd.aemeasurable, by simp⟩ hp' hm' hs').trans
      (channelCapacity_le_sq_div hA hσ hα₁ hα₂)
  · refine csSup_le ?_ ?_
    · refine ⟨0, Measure.dirac 0, inferInstance, ?_, ?_, ?_, ?_⟩
      · exact measurePreserving_fst.quasiMeasurePreserving.ae (by
          simp only [mem_Icc]
          rw [ae_dirac_iff measurableSet_Icc]
          exact ⟨le_rfl, hA⟩)
      · have hm : ∫ ω : ℝ × ℝ, ω.1 ∂((Measure.dirac 0).prod (gaussianReal 0 (gaussianVar σ))) =
            ∫ x : ℝ, x ∂(((Measure.dirac 0).prod
              (gaussianReal 0 (gaussianVar σ))).map Prod.fst) :=
          (integral_map measurable_fst.aemeasurable
            (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x) _)).symm
        rw [hm, Measure.map_fst_prod, measure_univ, one_smul, integral_dirac]
        exact mul_nonneg hα₁ hA
      · have hs :
            ∫ ω : ℝ × ℝ, ω.1 ^ 2 ∂((Measure.dirac 0).prod (gaussianReal 0 (gaussianVar σ))) =
            ∫ x : ℝ, x ^ 2 ∂(((Measure.dirac 0).prod
              (gaussianReal 0 (gaussianVar σ))).map Prod.fst) :=
          (integral_map measurable_fst.aemeasurable
            (by fun_prop : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2) _)).symm
        rw [hs, Measure.map_fst_prod, measure_univ, one_smul, integral_dirac, zero_pow two_ne_zero]
        exact mul_nonneg hα₂ (sq_nonneg A)
      · have hlaw : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianReal 0 (gaussianVar σ))
            ((Measure.dirac 0).prod (gaussianReal 0 (gaussianVar σ))) :=
          ⟨measurable_snd.aemeasurable, by simp⟩
        rw [mutualInfoRV_add_gaussian_eq_channelMutualInfo measurable_fst.aemeasurable
          (indepFun_prod_fst_snd (Measure.dirac 0) (gaussianReal 0 (gaussianVar σ))) hlaw]
        simp
    · rintro r ⟨μ, hprob, hp, hm, hs, hr⟩
      rw [hr]
      exact mutualInfoRV_add_gaussian_le_channelCapacity hA hσ measurable_fst.aemeasurable
        (indepFun_prod_fst_snd μ (gaussianReal 0 (gaussianVar σ)))
        ⟨measurable_snd.aemeasurable, by simp⟩ hp hm hs

/-- Monotonicity of `channelCapacity` in the normalized first-moment parameter `α₁`. -/
theorem channelCapacity_mono_left {σ α₁ β₁ α₂ A : ℝ}
    (hA : 0 ≤ A) (hσ : 0 < σ) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (h : α₁ ≤ β₁) :
    channelCapacity σ α₁ α₂ A ≤ channelCapacity σ β₁ α₂ A :=
  channelCapacity_le hA hα₁ hα₂ fun μ hμ ↦
    le_csSup (channelCapacity_set_bddAbove hA hσ) ⟨μ, hμ.mono hA h le_rfl, rfl⟩

/-- Monotonicity of `channelCapacity` in the normalized second-moment parameter `α₂`. -/
theorem channelCapacity_mono_right {σ α₁ α₂ β₂ A : ℝ}
    (hA : 0 ≤ A) (hσ : 0 < σ) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂) (h : α₂ ≤ β₂) :
    channelCapacity σ α₁ α₂ A ≤ channelCapacity σ α₁ β₂ A :=
  channelCapacity_le hA hα₁ hα₂ fun μ hμ ↦
    le_csSup (channelCapacity_set_bddAbove hA hσ) ⟨μ, hμ.mono hA le_rfl h, rfl⟩

/-- When `1 / 2 ≤ α₁`, the first-moment constraint saturates at `1 / 2` by symmetry `X ↦ A - X`. -/
theorem channelCapacity_eq_half_left {σ α₁ α₂ A : ℝ}
    (hA : 0 ≤ A) (hσ : 0 < σ) (hα₂ : 0 ≤ α₂) (hα₁ : 1 / 2 ≤ α₁) :
    channelCapacity σ α₁ α₂ A = channelCapacity σ (1 / 2) α₂ A := by
  apply le_antisymm
  · refine channelCapacity_le hA (by positivity) hα₂ fun μ hμ ↦ ?_
    let _ := hμ.isProbabilityMeasure
    rcases le_or_gt (∫ x, x ∂μ) (A / 2) with hm | hm
    · exact toReal_channelMutualInfo_le_channelCapacity hA hσ
        ⟨hμ.isProbabilityMeasure, hμ.ae_mem_Icc, by linarith, hμ.integral_sq_le⟩
    · rw [← channelMutualInfo_gaussianChannelKernel_map_sub μ σ A]
      exact toReal_channelMutualInfo_le_channelCapacity hA hσ (hμ.map_sub hA hm.le)
  · exact channelCapacity_mono_left hA hσ (by positivity) hα₂ hα₁

/-- When `1 / 2 ≤ α₁`, the first-moment constraint is inactive: `C(α₁, α₂, A) = C(1, α₂, A)`. -/
theorem channelCapacity_eq_one_left_of_half_le {σ α₁ α₂ A : ℝ}
    (hA : 0 ≤ A) (hσ : 0 < σ) (hα₂ : 0 ≤ α₂) (hα₁ : 1 / 2 ≤ α₁) :
    channelCapacity σ α₁ α₂ A = channelCapacity σ 1 α₂ A :=
  (channelCapacity_eq_half_left hA hσ hα₂ hα₁).trans
    (channelCapacity_eq_half_left hA hσ hα₂ (by norm_num)).symm

/-- When `√α₂ ≤ α₁`, Cauchy–Schwarz makes the first-moment constraint inactive:
`C(α₁, α₂, A) = C(1, α₂, A)`. -/
theorem channelCapacity_eq_one_left_of_sqrt_le {σ α₁ α₂ A : ℝ}
    (hA : 0 ≤ A) (hσ : 0 < σ) (hα₂ : 0 ≤ α₂) (hα₁ : Real.sqrt α₂ ≤ α₁) :
    channelCapacity σ α₁ α₂ A = channelCapacity σ 1 α₂ A := by
  have h1 : channelCapacity σ 1 α₂ A ≤ channelCapacity σ α₁ α₂ A := by
    refine channelCapacity_le hA zero_le_one hα₂ fun μ hμ ↦ ?_
    have hmean_sq : (∫ x, x ∂μ) ^ 2 ≤ α₂ * A ^ 2 :=
      (hμ.sq_integral_id_le_integral_sq hA).trans hμ.integral_sq_le
    have hmean_le : ∫ x, x ∂μ ≤ α₁ * A := by
      have hsqrt : ∫ x, x ∂μ ≤ Real.sqrt (α₂ * A ^ 2) :=
        Real.le_sqrt_of_sq_le hmean_sq
      rw [Real.sqrt_mul hα₂, Real.sqrt_sq hA] at hsqrt
      exact hsqrt.trans (mul_le_mul_of_nonneg_right hα₁ hA)
    exact toReal_channelMutualInfo_le_channelCapacity hA hσ
      ⟨hμ.isProbabilityMeasure, hμ.ae_mem_Icc, hmean_le, hμ.integral_sq_le⟩
  rcases le_total α₁ 1 with hle1 | hge1
  · exact le_antisymm
      (channelCapacity_mono_left hA hσ ((Real.sqrt_nonneg α₂).trans hα₁) hα₂ hle1) h1
  · refine le_antisymm ?_ h1
    refine channelCapacity_le hA ((Real.sqrt_nonneg α₂).trans hα₁) hα₂ fun μ hμ ↦ ?_
    exact toReal_channelMutualInfo_le_channelCapacity hA hσ
      ⟨hμ.isProbabilityMeasure, hμ.ae_mem_Icc, by linarith [hμ.integral_id_le_peak hA],
        hμ.integral_sq_le⟩

/-- Sharper inactive first-moment reduction (`min {√α₂, 1/2} ≤ α₁`):
`C(α₁, α₂, A) = C(1, α₂, A)`. -/
theorem channelCapacity_eq_one_left_of_min_le {σ α₁ α₂ A : ℝ}
    (hA : 0 ≤ A) (hσ : 0 < σ) (hα₂ : 0 ≤ α₂) (hα₁ : min (Real.sqrt α₂) (1 / 2) ≤ α₁) :
    channelCapacity σ α₁ α₂ A = channelCapacity σ 1 α₂ A := by
  rcases min_le_iff.mp hα₁ with h | h
  · exact channelCapacity_eq_one_left_of_sqrt_le hA hσ hα₂ h
  · exact channelCapacity_eq_one_left_of_half_le hA hσ hα₂ h

/-- Equation `(6)`: for all `α₁ ≥ max {√α₂, 1/2}`,
`C(α₁, α₂, A) = C(1, α₂, A)`. -/
theorem channelCapacity_eq_one_left {σ α₁ α₂ A : ℝ}
    (hA : 0 ≤ A) (hσ : 0 < σ) (hα₂ : 0 ≤ α₂) (hα₁ : max (Real.sqrt α₂) (1 / 2) ≤ α₁) :
    channelCapacity σ α₁ α₂ A = channelCapacity σ 1 α₂ A :=
  channelCapacity_eq_one_left_of_min_le hA hσ hα₂
    ((@min_le_max ℝ _ (Real.sqrt α₂) (1 / 2)).trans hα₁)

/-- When `1 / 2 ≤ α₂`, the second-moment constraint is inactive: `C(α₁, α₂, A) = C(α₁, 1, A)`. -/
theorem channelCapacity_eq_one_right_of_half_le {σ α₁ α₂ A : ℝ}
    (hA : 0 ≤ A) (hσ : 0 < σ) (hα₁ : 0 ≤ α₁) (hα₂ : 1 / 2 ≤ α₂) :
    channelCapacity σ α₁ α₂ A = channelCapacity σ α₁ 1 A := by
  have h1 : channelCapacity σ α₁ 1 A ≤ channelCapacity σ α₁ α₂ A := by
    refine channelCapacity_le hA hα₁ zero_le_one fun μ hμ ↦ ?_
    let _ := hμ.isProbabilityMeasure
    rcases le_or_gt (∫ x, x ∂μ) (A / 2) with hm | hm
    · have hsq : ∫ x, x ^ 2 ∂μ ≤ α₂ * A ^ 2 := by
        calc ∫ x, x ^ 2 ∂μ ≤ A * ∫ x, x ∂μ := hμ.integral_sq_le_mul_integral_id hA
          _ ≤ A * (A / 2) := mul_le_mul_of_nonneg_left hm hA
          _ = (1 / 2) * A ^ 2 := by ring
          _ ≤ α₂ * A ^ 2 := mul_le_mul_of_nonneg_right hα₂ (sq_nonneg A)
      exact toReal_channelMutualInfo_le_channelCapacity hA hσ
        ⟨hμ.isProbabilityMeasure, hμ.ae_mem_Icc, hμ.integral_id_le, hsq⟩
    · have hsub := hμ.map_sub hA hm.le
      have hsq : ∫ x, x ^ 2 ∂(μ.map (fun x ↦ A - x)) ≤ α₂ * A ^ 2 := by
        calc ∫ x, x ^ 2 ∂(μ.map (fun x ↦ A - x))
            ≤ A * ∫ x, x ∂(μ.map (fun x ↦ A - x)) := hsub.integral_sq_le_mul_integral_id hA
          _ ≤ A * ((1 / 2) * A) := mul_le_mul_of_nonneg_left hsub.integral_id_le hA
          _ = (1 / 2) * A ^ 2 := by ring
          _ ≤ α₂ * A ^ 2 := mul_le_mul_of_nonneg_right hα₂ (sq_nonneg A)
      have hmean : ∫ x, x ∂(μ.map (fun x ↦ A - x)) ≤ α₁ * A := by
        have h12 : (1 / 2 : ℝ) * A ≤ ∫ x, x ∂μ := by linarith
        exact hsub.integral_id_le.trans (h12.trans hμ.integral_id_le)
      rw [← channelMutualInfo_gaussianChannelKernel_map_sub μ σ A]
      exact toReal_channelMutualInfo_le_channelCapacity hA hσ
        ⟨hsub.isProbabilityMeasure, hsub.ae_mem_Icc, hmean, hsq⟩
  rcases le_total α₂ 1 with hle1 | hge1
  · exact le_antisymm (channelCapacity_mono_right hA hσ hα₁ (by positivity) hle1) h1
  · refine le_antisymm ?_ h1
    refine channelCapacity_le hA hα₁ (by positivity) fun μ hμ ↦ ?_
    have hsq : ∫ x, x ^ 2 ∂μ ≤ 1 * A ^ 2 :=
      (hμ.integral_sq_le_mul_integral_id hA).trans
        (by nlinarith [hμ.integral_id_le_peak hA, hA])
    exact toReal_channelMutualInfo_le_channelCapacity hA hσ
      ⟨hμ.isProbabilityMeasure, hμ.ae_mem_Icc, hμ.integral_id_le, hsq⟩

/-- When `α₁ ≤ α₂`, the peak-first-moment inequality `E[X²] ≤ A E[X] ≤ α₁ A² ≤ α₂ A²` makes
the second-moment constraint inactive: `C(α₁, α₂, A) = C(α₁, 1, A)`. -/
theorem channelCapacity_eq_one_right_of_le {σ α₁ α₂ A : ℝ}
    (hA : 0 ≤ A) (hσ : 0 < σ) (hα₁ : 0 ≤ α₁) (hα₂ : α₁ ≤ α₂) :
    channelCapacity σ α₁ α₂ A = channelCapacity σ α₁ 1 A := by
  have h1 : channelCapacity σ α₁ 1 A ≤ channelCapacity σ α₁ α₂ A := by
    refine channelCapacity_le hA hα₁ zero_le_one fun μ hμ ↦ ?_
    have hsq : ∫ x, x ^ 2 ∂μ ≤ α₂ * A ^ 2 := by
      calc ∫ x, x ^ 2 ∂μ ≤ A * ∫ x, x ∂μ := hμ.integral_sq_le_mul_integral_id hA
        _ ≤ A * (α₁ * A) := mul_le_mul_of_nonneg_left hμ.integral_id_le hA
        _ = α₁ * A ^ 2 := by ring
        _ ≤ α₂ * A ^ 2 := mul_le_mul_of_nonneg_right hα₂ (sq_nonneg A)
    exact toReal_channelMutualInfo_le_channelCapacity hA hσ
      ⟨hμ.isProbabilityMeasure, hμ.ae_mem_Icc, hμ.integral_id_le, hsq⟩
  rcases le_total α₂ 1 with hle1 | hge1
  · exact le_antisymm (channelCapacity_mono_right hA hσ hα₁ (hα₁.trans hα₂) hle1) h1
  · refine le_antisymm ?_ h1
    refine channelCapacity_le hA hα₁ (hα₁.trans hα₂) fun μ hμ ↦ ?_
    have hsq : ∫ x, x ^ 2 ∂μ ≤ 1 * A ^ 2 :=
      (hμ.integral_sq_le_mul_integral_id hA).trans
        (by nlinarith [hμ.integral_id_le_peak hA, hA])
    exact toReal_channelMutualInfo_le_channelCapacity hA hσ
      ⟨hμ.isProbabilityMeasure, hμ.ae_mem_Icc, hμ.integral_id_le, hsq⟩

/-- Sharper inactive second-moment reduction (`min {α₁, 1/2} ≤ α₂`):
`C(α₁, α₂, A) = C(α₁, 1, A)`. -/
theorem channelCapacity_eq_one_right_of_min_le {σ α₁ α₂ A : ℝ}
    (hA : 0 ≤ A) (hσ : 0 < σ) (hα₁ : 0 ≤ α₁) (hα₂ : min α₁ (1 / 2) ≤ α₂) :
    channelCapacity σ α₁ α₂ A = channelCapacity σ α₁ 1 A := by
  rcases min_le_iff.mp hα₂ with h | h
  · exact channelCapacity_eq_one_right_of_le hA hσ hα₁ h
  · exact channelCapacity_eq_one_right_of_half_le hA hσ hα₁ h

/-- Equation `(7)`: for all `α₂ ≥ max {α₁, 1/2}`,
`C(α₁, α₂, A) = C(α₁, 1, A)`. -/
theorem channelCapacity_eq_one_right {σ α₁ α₂ A : ℝ}
    (hA : 0 ≤ A) (hσ : 0 < σ) (hα₁ : 0 ≤ α₁) (hα₂ : max α₁ (1 / 2) ≤ α₂) :
    channelCapacity σ α₁ α₂ A = channelCapacity σ α₁ 1 A :=
  channelCapacity_eq_one_right_of_min_le hA hσ hα₁ ((@min_le_max ℝ _ α₁ (1 / 2)).trans hα₂)

end Capacity

/-! ### Normalizing exponential-polynomial integrals `zeta` -/

section Zeta

/-- Exponential-polynomial normalizing integrals
$\zeta_i(\lambda_1, \lambda_2) = \int_0^1 y^i e^{-\lambda_1 y - \lambda_2 y^2}\,dy$. -/
noncomputable def zeta (i : ℕ) (l₁ l₂ : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..1, y ^ i * Real.exp (-l₁ * y - l₂ * y ^ 2)

/-- Definitional unfolding of `zeta`. -/
theorem zeta_def (i : ℕ) (l₁ l₂ : ℝ) :
    zeta i l₁ l₂ = ∫ y in (0 : ℝ)..1, y ^ i * Real.exp (-l₁ * y - l₂ * y ^ 2) :=
  rfl

/-- Every normalizing integral `zeta i l₁ l₂` is strictly positive for all `i, l₁, l₂`. -/
theorem zeta_pos (i : ℕ) (l₁ l₂ : ℝ) : 0 < zeta i l₁ l₂ := by
  rw [zeta_def]
  refine intervalIntegral.integral_pos zero_lt_one ?_ ?_ ?_
  · exact (by fun_prop :
      Continuous fun y : ℝ ↦ y ^ i * Real.exp (-l₁ * y - l₂ * y ^ 2)).continuousOn
  · intro y hy
    exact mul_nonneg (pow_nonneg hy.1.le i) (Real.exp_pos _).le
  · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
    exact mul_pos (by positivity) (Real.exp_pos _)

/-- Every normalizing integral `zeta i l₁ l₂` is nonzero. -/
theorem zeta_ne_zero (i : ℕ) (l₁ l₂ : ℝ) : zeta i l₁ l₂ ≠ 0 :=
  (zeta_pos i l₁ l₂).ne'

/-- Explicit values of `zeta i 0 0` for `i = 0, 1, 2`. -/
theorem zeta_zero_zero :
    zeta 0 0 0 = 1 ∧ zeta 1 0 0 = 1 / 2 ∧ zeta 2 0 0 = 1 / 3 := by
  refine ⟨?_, ?_, ?_⟩
  · have h : zeta 0 0 0 = ∫ _ in (0 : ℝ)..1, (1 : ℝ) := by simp [zeta_def]
    rw [h, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  · have h : zeta 1 0 0 = ∫ y in (0 : ℝ)..1, y := by simp [zeta_def]
    rw [h, integral_id]
    norm_num
  · have h : zeta 2 0 0 = ∫ y in (0 : ℝ)..1, y ^ 2 := by simp [zeta_def]
    rw [h, integral_pow]
    norm_num

private lemma hasDerivAt_exp_quad (l₁ l₂ y : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-l₁ * t - l₂ * t ^ 2))
      ((-l₁ - 2 * l₂ * y) * Real.exp (-l₁ * y - l₂ * y ^ 2)) y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -l₁ * t - l₂ * t ^ 2) (-l₁ - 2 * l₂ * y) y := by
    have ha := (hasDerivAt_id y).const_mul (-l₁)
    have hb := (hasDerivAt_pow 2 y).const_mul l₂
    convert ha.sub hb using 1
    · ext t; simp [id_eq]
    · simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]; ring
  convert h1.exp using 1
  ring

/-- Integration-by-parts recurrence at index `0`:
`2 * l₂ * zeta 1 l₁ l₂ + l₁ * zeta 0 l₁ l₂ = 1 - Real.exp (-(l₁ + l₂))`. -/
theorem zeta_rec_zero (l₁ l₂ : ℝ) :
    2 * l₂ * zeta 1 l₁ l₂ + l₁ * zeta 0 l₁ l₂ = 1 - Real.exp (-(l₁ + l₂)) := by
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub (a := (0 : ℝ)) (b := 1)
    (u := fun _ : ℝ ↦ (1 : ℝ)) (u' := fun _ : ℝ ↦ (0 : ℝ))
    (v := fun y : ℝ ↦ Real.exp (-l₁ * y - l₂ * y ^ 2))
    (v' := fun y : ℝ ↦ (-l₁ - 2 * l₂ * y) * Real.exp (-l₁ * y - l₂ * y ^ 2))
    (fun x _ ↦ hasDerivAt_const x (1 : ℝ))
    (fun x _ ↦ hasDerivAt_exp_quad l₁ l₂ x)
    (by simp)
    ((by fun_prop : Continuous fun y : ℝ ↦
      (-l₁ - 2 * l₂ * y) * Real.exp (-l₁ * y - l₂ * y ^ 2)).intervalIntegrable 0 1)
  have hsplit : (∫ y in (0 : ℝ)..1,
      (0 : ℝ) * Real.exp (-l₁ * y - l₂ * y ^ 2) +
        1 * ((-l₁ - 2 * l₂ * y) * Real.exp (-l₁ * y - l₂ * y ^ 2))) =
      (-l₁) * zeta 0 l₁ l₂ - (2 * l₂) * zeta 1 l₁ l₂ := by
    have hi0 : IntervalIntegrable (fun y : ℝ ↦ (-l₁) * (y ^ 0 * Real.exp (-l₁ * y - l₂ * y ^ 2)))
        volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hi1 : IntervalIntegrable (fun y : ℝ ↦ (2 * l₂) * (y ^ 1 * Real.exp (-l₁ * y - l₂ * y ^ 2)))
        volume 0 1 := (by fun_prop : Continuous _).intervalIntegrable 0 1
    have hfun : (fun y : ℝ ↦ (0 : ℝ) * Real.exp (-l₁ * y - l₂ * y ^ 2) +
        1 * ((-l₁ - 2 * l₂ * y) * Real.exp (-l₁ * y - l₂ * y ^ 2))) =
        fun y : ℝ ↦ (-l₁) * (y ^ 0 * Real.exp (-l₁ * y - l₂ * y ^ 2)) -
          (2 * l₂) * (y ^ 1 * Real.exp (-l₁ * y - l₂ * y ^ 2)) := by
      ext y; ring
    rw [hfun, intervalIntegral.integral_sub hi0 hi1, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, ← zeta_def, ← zeta_def]
  rw [hsplit] at hibp
  have hend : (1 : ℝ) * Real.exp (-l₁ * 1 - l₂ * 1 ^ 2) -
      (1 : ℝ) * Real.exp (-l₁ * 0 - l₂ * 0 ^ 2) = Real.exp (-(l₁ + l₂)) - 1 := by
    simp only [mul_one, one_pow, mul_zero, zero_pow two_ne_zero, sub_zero, Real.exp_zero, one_mul]
    ring_nf
  linarith

/-- Integration-by-parts recurrence for `i + 1`:
`2 * l₂ * zeta (i + 2) l₁ l₂ + l₁ * zeta (i + 1) l₁ l₂ - (i + 1) * zeta i l₁ l₂`
`= -Real.exp (-(l₁ + l₂))`. -/
theorem zeta_rec_succ (i : ℕ) (l₁ l₂ : ℝ) :
    2 * l₂ * zeta (i + 2) l₁ l₂ + l₁ * zeta (i + 1) l₁ l₂ -
      (i + 1 : ℝ) * zeta i l₁ l₂ = -Real.exp (-(l₁ + l₂)) := by
  have hibp := intervalIntegral.integral_deriv_mul_eq_sub (a := (0 : ℝ)) (b := 1)
    (u := fun y : ℝ ↦ y ^ (i + 1))
    (u' := fun y : ℝ ↦ ((i + 1 : ℕ) : ℝ) * y ^ i)
    (v := fun y : ℝ ↦ Real.exp (-l₁ * y - l₂ * y ^ 2))
    (v' := fun y : ℝ ↦ (-l₁ - 2 * l₂ * y) * Real.exp (-l₁ * y - l₂ * y ^ 2))
    (fun x _ ↦ hasDerivAt_pow (i + 1) x)
    (fun x _ ↦ hasDerivAt_exp_quad l₁ l₂ x)
    ((by fun_prop : Continuous _).intervalIntegrable 0 1)
    ((by fun_prop : Continuous _).intervalIntegrable 0 1)
  have h1 : IntervalIntegrable
      (fun y : ℝ ↦ ((i + 1 : ℝ) * (y ^ i * Real.exp (-l₁ * y - l₂ * y ^ 2)) -
        l₁ * (y ^ (i + 1) * Real.exp (-l₁ * y - l₂ * y ^ 2)))) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  have h2 : IntervalIntegrable
      (fun y : ℝ ↦ (2 * l₂) * (y ^ (i + 2) * Real.exp (-l₁ * y - l₂ * y ^ 2))) volume 0 1 :=
    (by fun_prop : Continuous _).intervalIntegrable 0 1
  have hfun : (fun y : ℝ ↦ ((i + 1 : ℕ) : ℝ) * y ^ i * Real.exp (-l₁ * y - l₂ * y ^ 2) +
      y ^ (i + 1) * ((-l₁ - 2 * l₂ * y) * Real.exp (-l₁ * y - l₂ * y ^ 2))) =
      fun y : ℝ ↦ ((i + 1 : ℝ) * (y ^ i * Real.exp (-l₁ * y - l₂ * y ^ 2)) -
        l₁ * (y ^ (i + 1) * Real.exp (-l₁ * y - l₂ * y ^ 2))) -
        (2 * l₂) * (y ^ (i + 2) * Real.exp (-l₁ * y - l₂ * y ^ 2)) := by
    ext y; push_cast; ring
  rw [hfun, intervalIntegral.integral_sub h1 h2,
    intervalIntegral.integral_sub ((by fun_prop : Continuous _).intervalIntegrable 0 1)
      ((by fun_prop : Continuous _).intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, ← zeta_def, ← zeta_def, ← zeta_def] at hibp
  have hend : (1 : ℝ) ^ (i + 1) * Real.exp (-l₁ * 1 - l₂ * 1 ^ 2) -
      (0 : ℝ) ^ (i + 1) * Real.exp (-l₁ * 0 - l₂ * 0 ^ 2) = Real.exp (-(l₁ + l₂)) := by
    simp [zero_pow (Nat.succ_ne_zero i)]; ring_nf
  linarith

/-- Closed-form evaluation of `zeta 0 l₁ 0`, `zeta 1 l₁ 0`, and `zeta 2 l₁ 0` for `l₁ ≠ 0`. -/
theorem zeta_zero_right {l₁ : ℝ} (hl₁ : l₁ ≠ 0) :
    zeta 0 l₁ 0 = (1 - Real.exp (-l₁)) / l₁ ∧
      zeta 1 l₁ 0 = (1 - (1 + l₁) * Real.exp (-l₁)) / l₁ ^ 2 ∧
      zeta 2 l₁ 0 = (2 - (l₁ ^ 2 + 2 * l₁ + 2) * Real.exp (-l₁)) / l₁ ^ 3 := by
  have r0 := zeta_rec_zero l₁ 0
  have r1 := zeta_rec_succ 0 l₁ 0
  have r2 := zeta_rec_succ 1 l₁ 0
  simp only [mul_zero, zero_mul, zero_add, add_zero, Nat.cast_zero, Nat.cast_one] at r0 r1 r2
  have hz0 : zeta 0 l₁ 0 = (1 - Real.exp (-l₁)) / l₁ := by
    rw [eq_div_iff hl₁]; linarith
  have hz1 : zeta 1 l₁ 0 = (1 - (1 + l₁) * Real.exp (-l₁)) / l₁ ^ 2 := by
    rw [eq_div_iff (pow_ne_zero 2 hl₁)]
    have hstep : l₁ * zeta 1 l₁ 0 = zeta 0 l₁ 0 - Real.exp (-l₁) := by linarith
    calc zeta 1 l₁ 0 * l₁ ^ 2
        = l₁ * (l₁ * zeta 1 l₁ 0) := by ring
      _ = l₁ * (zeta 0 l₁ 0 - Real.exp (-l₁)) := by rw [hstep]
      _ = l₁ * zeta 0 l₁ 0 - l₁ * Real.exp (-l₁) := by ring
      _ = (1 - Real.exp (-l₁)) - l₁ * Real.exp (-l₁) := by linarith
      _ = 1 - (1 + l₁) * Real.exp (-l₁) := by ring
  have hz2 : zeta 2 l₁ 0 = (2 - (l₁ ^ 2 + 2 * l₁ + 2) * Real.exp (-l₁)) / l₁ ^ 3 := by
    rw [eq_div_iff (pow_ne_zero 3 hl₁)]
    have hstep : l₁ * zeta 2 l₁ 0 = 2 * zeta 1 l₁ 0 - Real.exp (-l₁) := by linarith
    have hz1_mul : zeta 1 l₁ 0 * l₁ ^ 2 = 1 - (1 + l₁) * Real.exp (-l₁) :=
      (eq_div_iff (pow_ne_zero 2 hl₁)).mp hz1
    calc zeta 2 l₁ 0 * l₁ ^ 3
        = l₁ ^ 2 * (l₁ * zeta 2 l₁ 0) := by ring
      _ = l₁ ^ 2 * (2 * zeta 1 l₁ 0 - Real.exp (-l₁)) := by rw [hstep]
      _ = 2 * (zeta 1 l₁ 0 * l₁ ^ 2) - l₁ ^ 2 * Real.exp (-l₁) := by ring
      _ = 2 * (1 - (1 + l₁) * Real.exp (-l₁)) - l₁ ^ 2 * Real.exp (-l₁) := by rw [hz1_mul]
      _ = 2 - (l₁ ^ 2 + 2 * l₁ + 2) * Real.exp (-l₁) := by ring
  exact ⟨hz0, hz1, hz2⟩

/-- Closed-form ratio `zeta 1 l₁ 0 / zeta 0 l₁ 0` in Case 2. -/
theorem div_zeta_zero_right_one {l₁ : ℝ} (hl₁ : l₁ ≠ 0) :
    zeta 1 l₁ 0 / zeta 0 l₁ 0 = 1 / l₁ - Real.exp (-l₁) / (1 - Real.exp (-l₁)) := by
  obtain ⟨hz0, hz1, _⟩ := zeta_zero_right hl₁
  have hexp : 1 - Real.exp (-l₁) ≠ 0 := by
    have hz0_pos : 0 < zeta 0 l₁ 0 := zeta_pos 0 l₁ 0
    rw [hz0] at hz0_pos
    intro h0
    rw [h0, zero_div] at hz0_pos
    exact lt_irrefl 0 hz0_pos
  rw [hz0, hz1]
  field_simp [hl₁, hexp]
  ring

/-- Closed-form ratio `zeta 2 l₁ 0 / zeta 0 l₁ 0` in Case 2. -/
theorem div_zeta_zero_right_two {l₁ : ℝ} (hl₁ : l₁ ≠ 0) :
    zeta 2 l₁ 0 / zeta 0 l₁ 0 =
      2 / l₁ ^ 2 - Real.exp (-l₁) * (1 + 2 / l₁) / (1 - Real.exp (-l₁)) := by
  obtain ⟨hz0, _, hz2⟩ := zeta_zero_right hl₁
  have hexp : 1 - Real.exp (-l₁) ≠ 0 := by
    have hz0_pos : 0 < zeta 0 l₁ 0 := zeta_pos 0 l₁ 0
    rw [hz0] at hz0_pos
    intro h0
    rw [h0, zero_div] at hz0_pos
    exact lt_irrefl 0 hz0_pos
  rw [hz0, hz2]
  field_simp [hl₁, hexp]
  ring

private lemma mul_sqrt_pi_div {l₂ : ℝ} (hl₂ : 0 < l₂) :
    l₂ * Real.sqrt (Real.pi / l₂) = Real.sqrt (Real.pi * l₂) := by
  have hs : Real.sqrt l₂ ≠ 0 := (Real.sqrt_pos.mpr hl₂).ne'
  rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_mul Real.pi_pos.le]
  calc l₂ * (Real.sqrt Real.pi / Real.sqrt l₂)
      = Real.sqrt Real.pi * (l₂ / Real.sqrt l₂) := by ring
    _ = Real.sqrt Real.pi * Real.sqrt l₂ := by
        congr 1; rw [div_eq_iff hs, Real.mul_self_sqrt hl₂.le]

/-- Closed-form evaluation of `zeta 0 l₁ l₂` for `l₂ > 0` in terms of
`ProbabilityTheory.gaussianQ`. -/
theorem zeta_pos_right (l₁ : ℝ) {l₂ : ℝ} (hl₂ : 0 < l₂) :
    zeta 0 l₁ l₂ = Real.sqrt (Real.pi / l₂) * Real.exp (l₁ ^ 2 / (4 * l₂)) *
      (gaussianQ (l₁ / Real.sqrt (2 * l₂)) -
        gaussianQ ((l₁ + 2 * l₂) / Real.sqrt (2 * l₂))) := by
  set s : ℝ := Real.sqrt (2 * l₂)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 2 * l₂ := Real.sq_sqrt (by positivity)
  set c : ℝ := l₁ / s
  have hcomp_exp : ∀ y : ℝ, Real.exp (-l₁ * y - l₂ * y ^ 2) =
      Real.exp (l₁ ^ 2 / (4 * l₂)) * Real.exp (-(s * y + c) ^ 2 / 2) := by
    intro y
    rw [← Real.exp_add]
    congr 1
    dsimp only [c]
    field_simp [hs.ne']
    rw [show s ^ 2 = 2 * l₂ from hs_sq]
    ring
  rw [zeta_def]
  simp_rw [pow_zero, one_mul, hcomp_exp]
  rw [intervalIntegral.integral_const_mul]
  have hsub := intervalIntegral.integral_deriv_smul_comp (a := (0 : ℝ)) (b := 1)
    (f := fun y : ℝ ↦ s * y + c) (f' := fun _ : ℝ ↦ s)
    (g := fun u : ℝ ↦ Real.exp (-u ^ 2 / 2))
    (fun x _ ↦ by simpa using ((hasDerivAt_id x).const_mul s).add_const c)
    continuousOn_const (by fun_prop)
  simp only [smul_eq_mul, Function.comp_apply, intervalIntegral.integral_const_mul] at hsub
  have hint_u : ∫ y in (0 : ℝ)..1, Real.exp (-(s * y + c) ^ 2 / 2) =
      s⁻¹ * ∫ u in (s * 0 + c)..(s * 1 + c), Real.exp (-u ^ 2 / 2) := by
    calc ∫ y in (0 : ℝ)..1, Real.exp (-(s * y + c) ^ 2 / 2)
        = s⁻¹ * (s * ∫ y in (0 : ℝ)..1, Real.exp (-(s * y + c) ^ 2 / 2)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hs.ne', one_mul]
      _ = s⁻¹ * ∫ u in (s * 0 + c)..(s * 1 + c), Real.exp (-u ^ 2 / 2) := by
          rw [hsub]
  have ha_eq : s * 0 + c = l₁ / s := by simp [c]
  have hb_eq : s * 1 + c = (l₁ + 2 * l₂) / s := by
    dsimp only [c]
    rw [mul_one, eq_div_iff hs.ne', add_mul, div_mul_cancel₀ _ hs.ne',
      show s * s = s ^ 2 by ring, hs_sq]
    ring
  have hq : ∫ u in (s * 0 + c)..(s * 1 + c), Real.exp (-u ^ 2 / 2) =
      Real.sqrt (2 * Real.pi) * (gaussianQ (l₁ / s) - gaussianQ ((l₁ + 2 * l₂) / s)) := by
    have hcont : Continuous (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) := by fun_prop
    have hqa := gaussianQ_eq_half_sub_intervalIntegral (l₁ / s)
    have hqb := gaussianQ_eq_half_sub_intervalIntegral ((l₁ + 2 * l₂) / s)
    have hi1 : ∫ u in (0 : ℝ)..(l₁ / s), Real.exp (-u ^ 2 / 2) =
        Real.sqrt (2 * Real.pi) * (1 / 2 - gaussianQ (l₁ / s)) := by
      calc ∫ u in (0 : ℝ)..(l₁ / s), Real.exp (-u ^ 2 / 2)
          = Real.sqrt (2 * Real.pi) *
              ((Real.sqrt (2 * Real.pi))⁻¹ * ∫ u in (0 : ℝ)..(l₁ / s), Real.exp (-u ^ 2 / 2)) := by
            rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul]
        _ = Real.sqrt (2 * Real.pi) * (1 / 2 - gaussianQ (l₁ / s)) := by
            congr 1; linarith
    have hi2 : ∫ u in (0 : ℝ)..((l₁ + 2 * l₂) / s), Real.exp (-u ^ 2 / 2) =
        Real.sqrt (2 * Real.pi) * (1 / 2 - gaussianQ ((l₁ + 2 * l₂) / s)) := by
      calc ∫ u in (0 : ℝ)..((l₁ + 2 * l₂) / s), Real.exp (-u ^ 2 / 2)
          = Real.sqrt (2 * Real.pi) * ((Real.sqrt (2 * Real.pi))⁻¹ *
              ∫ u in (0 : ℝ)..((l₁ + 2 * l₂) / s), Real.exp (-u ^ 2 / 2)) := by
            rw [← mul_assoc, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne', one_mul]
        _ = Real.sqrt (2 * Real.pi) * (1 / 2 - gaussianQ ((l₁ + 2 * l₂) / s)) := by
            congr 1; linarith
    rw [ha_eq, hb_eq, ← intervalIntegral.integral_interval_sub_left (a := (0 : ℝ))
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _), hi1, hi2]
    ring
  rw [hint_u, hq]
  have hpref : s⁻¹ * Real.sqrt (2 * Real.pi) = Real.sqrt (Real.pi / l₂) := by
    dsimp only [s]
    rw [Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two,
      Real.sqrt_div Real.pi_pos.le]
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp [hs2]
  calc Real.exp (l₁ ^ 2 / (4 * l₂)) *
        (s⁻¹ * (Real.sqrt (2 * Real.pi) *
          (gaussianQ (l₁ / s) - gaussianQ ((l₁ + 2 * l₂) / s))))
      = Real.exp (l₁ ^ 2 / (4 * l₂)) * (s⁻¹ * Real.sqrt (2 * Real.pi)) *
          (gaussianQ (l₁ / s) - gaussianQ ((l₁ + 2 * l₂) / s)) := by ring
    _ = Real.sqrt (Real.pi / l₂) * Real.exp (l₁ ^ 2 / (4 * l₂)) *
          (gaussianQ (l₁ / s) - gaussianQ ((l₁ + 2 * l₂) / s)) := by
        rw [hpref]; ring

/-- Closed-form evaluation of `zeta 0 0 l₂` for `l₂ > 0`. -/
theorem zeta_zero_left {l₂ : ℝ} (hl₂ : 0 < l₂) :
    zeta 0 0 l₂ = Real.sqrt (Real.pi / l₂) * (1 / 2 - gaussianQ (Real.sqrt (2 * l₂))) := by
  have h := zeta_pos_right 0 hl₂
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, Real.exp_zero,
    mul_one, gaussianQ_zero, zero_add] at h
  have harg : 2 * l₂ / Real.sqrt (2 * l₂) = Real.sqrt (2 * l₂) := by
    rw [div_eq_iff (Real.sqrt_pos.mpr (by positivity)).ne', Real.mul_self_sqrt (by positivity)]
  rwa [harg] at h

/-- Closed-form equivalence for Case 3's second-moment equation
when `l₂ > 0`. -/
theorem div_zeta_zero_left_two_eq_iff {l₂ : ℝ} (hl₂ : 0 < l₂) (α₂ : ℝ) :
    zeta 2 0 l₂ / zeta 0 0 l₂ = α₂ ↔
      2 * Real.sqrt (Real.pi * l₂) * ((2 * l₂)⁻¹ - α₂) *
        (1 / 2 - gaussianQ (Real.sqrt (2 * l₂))) = Real.exp (-l₂) := by
  have hz0_pos : 0 < zeta 0 0 l₂ := zeta_pos 0 0 l₂
  have rec2 := zeta_rec_succ 0 0 l₂
  simp only [zero_mul, add_zero, Nat.cast_zero, zero_add, one_mul] at rec2
  have hident : 2 * l₂ * ((2 * l₂)⁻¹ - zeta 2 0 l₂ / zeta 0 0 l₂) * zeta 0 0 l₂ =
      Real.exp (-l₂) := by
    have hmul : (2 * l₂)⁻¹ * zeta 0 0 l₂ - zeta 2 0 l₂ = Real.exp (-l₂) / (2 * l₂) := by
      have h2 : (2 : ℝ) * l₂ ≠ 0 := by positivity
      rw [eq_div_iff h2]
      calc ((2 * l₂)⁻¹ * zeta 0 0 l₂ - zeta 2 0 l₂) * (2 * l₂)
          = (2 * l₂)⁻¹ * (2 * l₂) * zeta 0 0 l₂ - 2 * l₂ * zeta 2 0 l₂ := by ring
        _ = zeta 0 0 l₂ - 2 * l₂ * zeta 2 0 l₂ := by rw [inv_mul_cancel₀ h2, one_mul]
        _ = Real.exp (-l₂) := by linarith
    calc 2 * l₂ * ((2 * l₂)⁻¹ - zeta 2 0 l₂ / zeta 0 0 l₂) * zeta 0 0 l₂
        = 2 * l₂ * ((2 * l₂)⁻¹ * zeta 0 0 l₂ - zeta 2 0 l₂) := by
          field_simp [hz0_pos.ne']
      _ = 2 * l₂ * (Real.exp (-l₂) / (2 * l₂)) := by rw [hmul]
      _ = Real.exp (-l₂) := mul_div_cancel₀ _ (by positivity)
  have hident' : 2 * Real.sqrt (Real.pi * l₂) * ((2 * l₂)⁻¹ - zeta 2 0 l₂ / zeta 0 0 l₂) *
      (1 / 2 - gaussianQ (Real.sqrt (2 * l₂))) = Real.exp (-l₂) := by
    calc 2 * Real.sqrt (Real.pi * l₂) * ((2 * l₂)⁻¹ - zeta 2 0 l₂ / zeta 0 0 l₂) *
          (1 / 2 - gaussianQ (Real.sqrt (2 * l₂)))
        = 2 * (l₂ * Real.sqrt (Real.pi / l₂)) * ((2 * l₂)⁻¹ - zeta 2 0 l₂ / zeta 0 0 l₂) *
            (1 / 2 - gaussianQ (Real.sqrt (2 * l₂))) := by rw [mul_sqrt_pi_div hl₂]
      _ = 2 * l₂ * ((2 * l₂)⁻¹ - zeta 2 0 l₂ / zeta 0 0 l₂) *
            (Real.sqrt (Real.pi / l₂) * (1 / 2 - gaussianQ (Real.sqrt (2 * l₂)))) := by ring
      _ = 2 * l₂ * ((2 * l₂)⁻¹ - zeta 2 0 l₂ / zeta 0 0 l₂) * zeta 0 0 l₂ := by
            rw [← zeta_zero_left hl₂]
      _ = Real.exp (-l₂) := hident
  have hq_pos : 0 < 1 / 2 - gaussianQ (Real.sqrt (2 * l₂)) := by
    have hz := zeta_zero_left hl₂
    have hsp : 0 < Real.sqrt (Real.pi / l₂) := Real.sqrt_pos.mpr (by positivity)
    nlinarith
  constructor
  · intro h
    rwa [← h]
  · intro h
    have hdiff : 2 * Real.sqrt (Real.pi * l₂) * (1 / 2 - gaussianQ (Real.sqrt (2 * l₂))) *
        (zeta 2 0 l₂ / zeta 0 0 l₂ - α₂) = 0 := by linarith
    have hfac : 2 * Real.sqrt (Real.pi * l₂) * (1 / 2 - gaussianQ (Real.sqrt (2 * l₂))) ≠ 0 := by
      positivity
    rcases mul_eq_zero.mp hdiff with h0 | h0
    · exact absurd h0 hfac
    · exact sub_eq_zero.mp h0

/-- Closed-form equivalence for Case 3's strict first-moment inequality. -/
theorem div_zeta_zero_left_one_lt_iff {l₂ : ℝ} (hl₂ : 0 < l₂) (α₁ : ℝ) :
    zeta 1 0 l₂ / zeta 0 0 l₂ < α₁ ↔
      1 - Real.exp (-l₂) <
        2 * Real.sqrt (Real.pi * l₂) * α₁ * (1 / 2 - gaussianQ (Real.sqrt (2 * l₂))) := by
  have hz0_pos : 0 < zeta 0 0 l₂ := zeta_pos 0 0 l₂
  have rec0 := zeta_rec_zero 0 l₂
  simp only [zero_mul, add_zero, zero_add] at rec0
  have hrhs : 2 * Real.sqrt (Real.pi * l₂) * α₁ * (1 / 2 - gaussianQ (Real.sqrt (2 * l₂))) =
      2 * l₂ * α₁ * zeta 0 0 l₂ := by
    rw [zeta_zero_left hl₂, ← mul_sqrt_pi_div hl₂]
    ring
  rw [hrhs, ← rec0, div_lt_iff₀ hz0_pos]
  constructor <;> intro h <;> nlinarith

/-- Closed-form equivalence for Case 3's non-strict first-moment inequality (`\le`). -/
theorem div_zeta_zero_left_one_le_iff {l₂ : ℝ} (hl₂ : 0 < l₂) (α₁ : ℝ) :
    zeta 1 0 l₂ / zeta 0 0 l₂ ≤ α₁ ↔
      1 - Real.exp (-l₂) ≤
        2 * Real.sqrt (Real.pi * l₂) * α₁ * (1 / 2 - gaussianQ (Real.sqrt (2 * l₂))) := by
  have hz0_pos : 0 < zeta 0 0 l₂ := zeta_pos 0 0 l₂
  have rec0 := zeta_rec_zero 0 l₂
  simp only [zero_mul, add_zero, zero_add] at rec0
  have hrhs : 2 * Real.sqrt (Real.pi * l₂) * α₁ * (1 / 2 - gaussianQ (Real.sqrt (2 * l₂))) =
      2 * l₂ * α₁ * zeta 0 0 l₂ := by
    rw [zeta_zero_left hl₂, ← mul_sqrt_pi_div hl₂]
    ring
  rw [hrhs, ← rec0, div_le_iff₀ hz0_pos]
  constructor <;> intro h <;> nlinarith

/-- Closed-form equivalence for Case 4's first-moment equation when `l₂ > 0`. -/
theorem div_zeta_one_eq_iff (l₁ : ℝ) {l₂ : ℝ} (hl₂ : 0 < l₂) (α₁ : ℝ) :
    zeta 1 l₁ l₂ / zeta 0 l₁ l₂ = α₁ ↔
      Real.sqrt (Real.pi * l₂) * Real.exp (l₁ ^ 2 / (4 * l₂)) * (2 * α₁ + l₁ / l₂) *
        (gaussianQ (l₁ / Real.sqrt (2 * l₂)) -
          gaussianQ ((l₁ + 2 * l₂) / Real.sqrt (2 * l₂))) =
        1 - Real.exp (-(l₁ + l₂)) := by
  have hz0_pos : 0 < zeta 0 l₁ l₂ := zeta_pos 0 l₁ l₂
  have rec0 := zeta_rec_zero l₁ l₂
  have hlhs : Real.sqrt (Real.pi * l₂) * Real.exp (l₁ ^ 2 / (4 * l₂)) * (2 * α₁ + l₁ / l₂) *
      (gaussianQ (l₁ / Real.sqrt (2 * l₂)) - gaussianQ ((l₁ + 2 * l₂) / Real.sqrt (2 * l₂))) =
      (2 * l₂ * α₁ + l₁) * zeta 0 l₁ l₂ := by
    have h2 : (2 * α₁ + l₁ / l₂) * l₂ = 2 * l₂ * α₁ + l₁ := by
      field_simp [hl₂.ne']
    rw [← mul_sqrt_pi_div hl₂, zeta_pos_right l₁ hl₂]
    calc l₂ * Real.sqrt (Real.pi / l₂) * Real.exp (l₁ ^ 2 / (4 * l₂)) * (2 * α₁ + l₁ / l₂) *
          (gaussianQ (l₁ / Real.sqrt (2 * l₂)) -
            gaussianQ ((l₁ + 2 * l₂) / Real.sqrt (2 * l₂)))
        = (2 * α₁ + l₁ / l₂) * l₂ *
            (Real.sqrt (Real.pi / l₂) * Real.exp (l₁ ^ 2 / (4 * l₂)) *
              (gaussianQ (l₁ / Real.sqrt (2 * l₂)) -
                gaussianQ ((l₁ + 2 * l₂) / Real.sqrt (2 * l₂)))) := by ring
      _ = (2 * l₂ * α₁ + l₁) *
            (Real.sqrt (Real.pi / l₂) * Real.exp (l₁ ^ 2 / (4 * l₂)) *
              (gaussianQ (l₁ / Real.sqrt (2 * l₂)) -
                gaussianQ ((l₁ + 2 * l₂) / Real.sqrt (2 * l₂)))) := by rw [h2]
  rw [hlhs, ← rec0, div_eq_iff hz0_pos.ne']
  constructor <;> intro h
  · rw [h]; ring
  · have hdiff : 2 * l₂ * (zeta 1 l₁ l₂ - α₁ * zeta 0 l₁ l₂) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with h2 | hsub
    · exfalso; linarith
    · exact sub_eq_zero.mp hsub

/-- Closed-form equivalence for Case 4's second-moment equation (repaired `\label{eq:c4_2}`)
when `l₂ > 0`. -/
theorem div_zeta_two_eq_iff (l₁ : ℝ) {l₂ : ℝ} (hl₂ : 0 < l₂) (α₂ : ℝ) :
    zeta 2 l₁ l₂ / zeta 0 l₁ l₂ = α₂ ↔
      Real.sqrt (Real.pi / l₂) * Real.exp (l₁ ^ 2 / (4 * l₂)) *
        (α₂ - (2 * l₂ + l₁ ^ 2) / (4 * l₂ ^ 2)) *
        (gaussianQ (l₁ / Real.sqrt (2 * l₂)) -
          gaussianQ ((l₁ + 2 * l₂) / Real.sqrt (2 * l₂))) =
        (2 * l₂)⁻¹ * Real.exp (-(l₁ + l₂)) * (l₁ / (2 * l₂) - 1) - l₁ / (4 * l₂ ^ 2) := by
  have hz0_pos : 0 < zeta 0 l₁ l₂ := zeta_pos 0 l₁ l₂
  have rec0 := zeta_rec_zero l₁ l₂
  have rec1 := zeta_rec_succ 0 l₁ l₂
  simp only [Nat.cast_zero, zero_add, one_mul] at rec1
  have hzeta2_ident : zeta 2 l₁ l₂ - (2 * l₂ + l₁ ^ 2) / (4 * l₂ ^ 2) * zeta 0 l₁ l₂ =
      (2 * l₂)⁻¹ * Real.exp (-(l₁ + l₂)) * (l₁ / (2 * l₂) - 1) - l₁ / (4 * l₂ ^ 2) := by
    have h4 : (4 : ℝ) * l₂ ^ 2 ≠ 0 := by positivity
    rw [← sub_eq_zero]
    have hcalc : (zeta 2 l₁ l₂ - (2 * l₂ + l₁ ^ 2) / (4 * l₂ ^ 2) * zeta 0 l₁ l₂ -
        ((2 * l₂)⁻¹ * Real.exp (-(l₁ + l₂)) * (l₁ / (2 * l₂) - 1) - l₁ / (4 * l₂ ^ 2))) *
        (4 * l₂ ^ 2) = 0 := by
      have h1 : (2 * l₂ + l₁ ^ 2) / (4 * l₂ ^ 2) * (4 * l₂ ^ 2) = 2 * l₂ + l₁ ^ 2 :=
        div_mul_cancel₀ _ h4
      have h2 : l₁ / (4 * l₂ ^ 2) * (4 * l₂ ^ 2) = l₁ := div_mul_cancel₀ _ h4
      have h3 : ((2 * l₂)⁻¹ * Real.exp (-(l₁ + l₂)) * (l₁ / (2 * l₂) - 1)) * (4 * l₂ ^ 2) =
          Real.exp (-(l₁ + l₂)) * (l₁ - 2 * l₂) := by
        field_simp [hl₂.ne']
        ring
      calc (zeta 2 l₁ l₂ - (2 * l₂ + l₁ ^ 2) / (4 * l₂ ^ 2) * zeta 0 l₁ l₂ -
            ((2 * l₂)⁻¹ * Real.exp (-(l₁ + l₂)) * (l₁ / (2 * l₂) - 1) - l₁ / (4 * l₂ ^ 2))) *
            (4 * l₂ ^ 2)
          = 4 * l₂ ^ 2 * zeta 2 l₁ l₂ -
              ((2 * l₂ + l₁ ^ 2) / (4 * l₂ ^ 2) * (4 * l₂ ^ 2)) * zeta 0 l₁ l₂ -
              ((2 * l₂)⁻¹ * Real.exp (-(l₁ + l₂)) * (l₁ / (2 * l₂) - 1)) * (4 * l₂ ^ 2) +
              (l₁ / (4 * l₂ ^ 2) * (4 * l₂ ^ 2)) := by ring
        _ = 4 * l₂ ^ 2 * zeta 2 l₁ l₂ - (2 * l₂ + l₁ ^ 2) * zeta 0 l₁ l₂ -
              Real.exp (-(l₁ + l₂)) * (l₁ - 2 * l₂) + l₁ := by rw [h1, h2, h3]
        _ = 2 * l₂ * (2 * l₂ * zeta 2 l₁ l₂ + l₁ * zeta 1 l₁ l₂ - zeta 0 l₁ l₂) -
              l₁ * (2 * l₂ * zeta 1 l₁ l₂ + l₁ * zeta 0 l₁ l₂) -
              Real.exp (-(l₁ + l₂)) * (l₁ - 2 * l₂) + l₁ := by ring
        _ = 2 * l₂ * (-Real.exp (-(l₁ + l₂))) - l₁ * (1 - Real.exp (-(l₁ + l₂))) -
              Real.exp (-(l₁ + l₂)) * (l₁ - 2 * l₂) + l₁ := by rw [rec1, rec0]
        _ = 0 := by ring
    exact (mul_eq_zero.mp hcalc).resolve_right h4
  have hlhs : Real.sqrt (Real.pi / l₂) * Real.exp (l₁ ^ 2 / (4 * l₂)) *
      (α₂ - (2 * l₂ + l₁ ^ 2) / (4 * l₂ ^ 2)) *
      (gaussianQ (l₁ / Real.sqrt (2 * l₂)) - gaussianQ ((l₁ + 2 * l₂) / Real.sqrt (2 * l₂))) =
      (α₂ - (2 * l₂ + l₁ ^ 2) / (4 * l₂ ^ 2)) * zeta 0 l₁ l₂ := by
    rw [zeta_pos_right l₁ hl₂]
    ring
  rw [hlhs, ← hzeta2_ident, div_eq_iff hz0_pos.ne']
  constructor <;> intro h
  · rw [h]; ring
  · have hdiff : (zeta 2 l₁ l₂ - α₂ * zeta 0 l₁ l₂) = 0 := by linarith
    exact sub_eq_zero.mp hdiff

end Zeta

end Papers.arxiv_2102_02388
