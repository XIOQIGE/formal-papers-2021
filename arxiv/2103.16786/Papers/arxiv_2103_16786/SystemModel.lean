module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuai Ma, Yunqi Zhang, Hang Li, Songtao Lu,
   Naofal Al-Dhahir, Sha Zhang, Shiyin Li, "Robust Beamforming Design for Covert
   Communications", arXiv:2103.16786 (v1), https://arxiv.org/abs/2103.16786. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real

import PaperLib.InformationTheory.KullbackLeibler.Gaussian
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic

/-!
# System Model, Rates, KL Divergence, and Covertness Constraints

Foundational definitions and properties for the multi-antenna unicast covert communication
system of Ma et al. (`arXiv:2103.16786v1`, Section II and Section III-A SDR equivalence):
channel inner products and gains, achievable rates at Carol and Bob, Willie's circularly
symmetric complex Gaussian likelihoods and exact Kullback-Leibler divergences, Pinsker-based
detection error lower bounds, ellipsoidal channel uncertainty sets, and the rank-one outer
product characterization for semidefinite relaxation.

## Main declarations

- `channelInner`, `channelGain`, `vecNormSq`: complex channel inner products and squared norms.
- `rateCarolH0`, `rateCarolH1`, `rateBob`: instantaneous achievable rates at Carol and Bob.
- `willieVarH0`, `willieVarH1`, `williePdf`, `willieMeasure`: Willie's received signal variances,
  circularly symmetric complex Gaussian densities, and product Gaussian measures.
- `klDivReal`, `toReal_klDiv_willieMeasure_eq`, `klDivReal_eq_zero_iff`: exact
  Kullback-Leibler divergences between Willie's hypothesis distributions.
- `totalVarDist`, `detectionErrorProb`, `one_sub_totalVarDist_le_detectionErrorProb`,
  `totalVarDist_le_sqrt_half_klDiv`, `covertness_of_klDiv_le`, `covertness_of_klDiv_symm_le`:
  total variation distance, Willie's detection error probability, and Pinsker bounds.
- `ellipsoidalUncertaintySet`: ellipsoidal channel estimation error region for Willie's CSI.
- `quadFormTrace`, `outerSelf_posSemidef_and_rank_le_one`,
  `exists_vec_outerSelf_of_posSemidef_rank_one`: rank-one semidefinite lifting lemmas.

## Source correspondence

- `Robust_covert.tex`, Section II (`Robust_covert.tex:384-526`).
- `Robust_covert.tex`, Section III-A (`Robust_covert.tex:575-580`).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open scoped ComplexOrder ENNReal Matrix

namespace Papers.arxiv_2103_16786

open MeasureTheory ProbabilityTheory InformationTheory Real

section SignalAndRates

variable {N : ℕ}

/-- Complex Hermitian inner product $\mathbf{h}^H \mathbf{w}$ of a channel vector `h` and a
beamforming vector `w` in $\mathbb{C}^N$. -/
@[expose] def channelInner (h w : Fin N → ℂ) : ℂ :=
  star h ⬝ᵥ w

/-- Definitional expansion of `channelInner`. -/
lemma channelInner_def (h w : Fin N → ℂ) :
    channelInner h w = star h ⬝ᵥ w :=
  rfl

/-- Entrywise sum expansion of `channelInner`. -/
lemma channelInner_apply (h w : Fin N → ℂ) :
    channelInner h w = ∑ i, star (h i) * w i :=
  rfl

/-- Effective channel power gain $|\mathbf{h}^H \mathbf{w}|^2$. -/
@[expose] def channelGain (h w : Fin N → ℂ) : ℝ :=
  Complex.normSq (channelInner h w)

/-- Definitional expansion of `channelGain`. -/
lemma channelGain_def (h w : Fin N → ℂ) :
    channelGain h w = Complex.normSq (channelInner h w) :=
  rfl

/-- `channelGain` is always nonnegative. -/
lemma channelGain_nonneg (h w : Fin N → ℂ) : 0 ≤ channelGain h w :=
  Complex.normSq_nonneg _

/-- Squared Euclidean norm $\|\mathbf{w}\|^2 = \sum_i |w_i|^2$ of a complex beamforming vector. -/
@[expose] def vecNormSq (w : Fin N → ℂ) : ℝ :=
  ∑ i, Complex.normSq (w i)

/-- Definitional expansion of `vecNormSq`. -/
lemma vecNormSq_def (w : Fin N → ℂ) :
    vecNormSq w = ∑ i, Complex.normSq (w i) :=
  rfl

/-- `vecNormSq` is always nonnegative. -/
lemma vecNormSq_nonneg (w : Fin N → ℂ) : 0 ≤ vecNormSq w :=
  Finset.sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

/-- `vecNormSq w = 0` if and only if `w = 0`. -/
@[simp]
lemma vecNormSq_eq_zero_iff {w : Fin N → ℂ} : vecNormSq w = 0 ↔ w = 0 := by
  rw [vecNormSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ Complex.normSq_nonneg _)]
  simp [funext_iff]

/-- Instantaneous achievable rate $R_{c,0}(\mathbf{w}_{c,0})$ at Carol under hypothesis
$\mathcal{H}_0$ (`Robust_covert.tex:421-426`). -/
@[expose] noncomputable def rateCarolH0 (hc wc0 : Fin N → ℂ) (σcSq : ℝ) : ℝ :=
  Real.logb 2 (1 + channelGain hc wc0 / σcSq)

/-- Definitional expansion of `rateCarolH0`. -/
lemma rateCarolH0_def (hc wc0 : Fin N → ℂ) (σcSq : ℝ) :
    rateCarolH0 hc wc0 σcSq = Real.logb 2 (1 + channelGain hc wc0 / σcSq) :=
  rfl

/-- Instantaneous achievable rate $R_{c,1}(\mathbf{w}_{c,1}, \mathbf{w}_b)$ at Carol under
hypothesis $\mathcal{H}_1$ (`Robust_covert.tex:421-426`). -/
@[expose] noncomputable def rateCarolH1 (hc wc1 wb : Fin N → ℂ) (σcSq : ℝ) : ℝ :=
  Real.logb 2 (1 + channelGain hc wc1 / (channelGain hc wb + σcSq))

/-- Definitional expansion of `rateCarolH1`. -/
lemma rateCarolH1_def (hc wc1 wb : Fin N → ℂ) (σcSq : ℝ) :
    rateCarolH1 hc wc1 wb σcSq =
      Real.logb 2 (1 + channelGain hc wc1 / (channelGain hc wb + σcSq)) :=
  rfl

/-- Instantaneous achievable rate $R_b(\mathbf{w}_{c,1}, \mathbf{w}_b)$ at Bob under hypothesis
$\mathcal{H}_1$ (`Robust_covert.tex:429-431`). -/
@[expose] noncomputable def rateBob (hb wc1 wb : Fin N → ℂ) (σbSq : ℝ) : ℝ :=
  Real.logb 2 (1 + channelGain hb wb / (channelGain hb wc1 + σbSq))

/-- Definitional expansion of `rateBob`. -/
lemma rateBob_def (hb wc1 wb : Fin N → ℂ) (σbSq : ℝ) :
    rateBob hb wc1 wb σbSq =
      Real.logb 2 (1 + channelGain hb wb / (channelGain hb wc1 + σbSq)) :=
  rfl

/-- `rateBob` is nonnegative when the receiver noise variance is positive. -/
lemma rateBob_nonneg (hb wc1 wb : Fin N → ℂ) {σbSq : ℝ} (hσ : 0 < σbSq) :
    0 ≤ rateBob hb wc1 wb σbSq := by
  rw [rateBob_def]
  apply Real.logb_nonneg (by norm_num)
  have h1 : 0 ≤ channelGain hb wb := channelGain_nonneg hb wb
  have h2 : 0 < channelGain hb wc1 + σbSq := add_pos_of_nonneg_of_pos (channelGain_nonneg _ _) hσ
  linarith [div_nonneg h1 h2.le]

/-- Carol's QoS equality $R_{c,1}(\mathbf{w}_{c,1}, \mathbf{w}_b) = R_{c,0}(\mathbf{w}_{c,0})$ is
equivalent to matching Carol's SINR $\frac{|\mathbf{h}_c^H \mathbf{w}_{c,1}|^2}{
|\mathbf{h}_c^H \mathbf{w}_b|^2 + \sigma_c^2} = \frac{|\mathbf{h}_c^H \mathbf{w}_{c,0}|^2}{
\sigma_c^2}$ when $\sigma_c^2 > 0$. -/
theorem rateCarolH1_eq_rateCarolH0_iff (hc wc0 wc1 wb : Fin N → ℂ) {σcSq : ℝ} (hσ : 0 < σcSq) :
    rateCarolH1 hc wc1 wb σcSq = rateCarolH0 hc wc0 σcSq ↔
      channelGain hc wc1 / (channelGain hc wb + σcSq) = channelGain hc wc0 / σcSq := by
  rw [rateCarolH1_def, rateCarolH0_def, Real.logb, Real.logb]
  have hden1 : 0 < channelGain hc wb + σcSq :=
    add_pos_of_nonneg_of_pos (channelGain_nonneg _ _) hσ
  have hpos1 : 0 < 1 + channelGain hc wc1 / (channelGain hc wb + σcSq) := by
    linarith [div_nonneg (channelGain_nonneg hc wc1) hden1.le]
  have hpos0 : 0 < 1 + channelGain hc wc0 / σcSq := by
    linarith [div_nonneg (channelGain_nonneg hc wc0) hσ.le]
  have hlog2 : Real.log 2 ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one (by norm_num) (by norm_num)
  rw [div_left_inj₀ hlog2, Real.log_injOn_pos.eq_iff hpos1 hpos0, add_right_inj]

end SignalAndRates

section WillieLikelihoodAndKL

variable {N : ℕ}

/-- Willie's received signal variance $\lambda_0 = |\mathbf{h}_w^H \mathbf{w}_{c,0}|^2 + \sigma_w^2$
under hypothesis $\mathcal{H}_0$ (`Robust_covert.tex:442-449`). -/
@[expose] def willieVarH0 (hw wc0 : Fin N → ℂ) (σwSq : ℝ) : ℝ :=
  channelGain hw wc0 + σwSq

/-- Definitional expansion of `willieVarH0`. -/
lemma willieVarH0_def (hw wc0 : Fin N → ℂ) (σwSq : ℝ) :
    willieVarH0 hw wc0 σwSq = channelGain hw wc0 + σwSq :=
  rfl

/-- `willieVarH0` is strictly positive when $\sigma_w^2 > 0$. -/
lemma willieVarH0_pos (hw wc0 : Fin N → ℂ) {σwSq : ℝ} (hσ : 0 < σwSq) :
    0 < willieVarH0 hw wc0 σwSq :=
  add_pos_of_nonneg_of_pos (channelGain_nonneg hw wc0) hσ

/-- Willie's received signal variance
$\lambda_1 = |\mathbf{h}_w^H \mathbf{w}_{c,1}|^2 + |\mathbf{h}_w^H \mathbf{w}_b|^2 + \sigma_w^2$
under hypothesis $\mathcal{H}_1$ (`Robust_covert.tex:442-449`). -/
@[expose] def willieVarH1 (hw wc1 wb : Fin N → ℂ) (σwSq : ℝ) : ℝ :=
  channelGain hw wc1 + channelGain hw wb + σwSq

/-- Definitional expansion of `willieVarH1`. -/
lemma willieVarH1_def (hw wc1 wb : Fin N → ℂ) (σwSq : ℝ) :
    willieVarH1 hw wc1 wb σwSq = channelGain hw wc1 + channelGain hw wb + σwSq :=
  rfl

/-- `willieVarH1` is strictly positive when $\sigma_w^2 > 0$. -/
lemma willieVarH1_pos (hw wc1 wb : Fin N → ℂ) {σwSq : ℝ} (hσ : 0 < σwSq) :
    0 < willieVarH1 hw wc1 wb σwSq :=
  add_pos_of_nonneg_of_pos
    (add_nonneg (channelGain_nonneg hw wc1) (channelGain_nonneg hw wb)) hσ

/-- Circularly symmetric complex Gaussian likelihood function
$p(y_w) = \frac{1}{\pi \lambda} \exp(-|y_w|^2 / \lambda)$ on $\mathbb{C}$
(`Robust_covert.tex:442-447`). -/
@[expose] noncomputable def williePdf (lam : ℝ) (y : ℂ) : ℝ :=
  (1 / (Real.pi * lam)) * Real.exp (-Complex.normSq y / lam)

/-- Definitional expansion of `williePdf`. -/
lemma williePdf_def (lam : ℝ) (y : ℂ) :
    williePdf lam y = (1 / (Real.pi * lam)) * Real.exp (-Complex.normSq y / lam) :=
  rfl

/-- `williePdf lam y` is strictly positive when `0 < lam`. -/
lemma williePdf_pos {lam : ℝ} (hlam : 0 < lam) (y : ℂ) :
    0 < williePdf lam y := by
  rw [williePdf_def]
  exact mul_pos (one_div_pos.mpr (mul_pos Real.pi_pos hlam)) (Real.exp_pos _)

/-- Probability measure on $\mathbb{R}^2 \simeq \mathbb{C}$ representing
$\mathcal{CN}(0, \lambda)$, whose real and imaginary components are independent
$\mathcal{N}(0, \lambda/2)$ random variables. -/
@[expose] noncomputable def willieMeasure (lam : ℝ) : Measure (Fin 2 → ℝ) :=
  Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 (Real.toNNReal (lam / 2))

/-- Definitional expansion of `willieMeasure`. -/
lemma willieMeasure_def (lam : ℝ) :
    willieMeasure lam = Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 (Real.toNNReal (lam / 2)) :=
  rfl

/-- `willieMeasure lam` is a probability measure. -/
instance instIsProbabilityMeasureWillieMeasure (lam : ℝ) :
    IsProbabilityMeasure (willieMeasure lam) := by
  rw [willieMeasure_def]
  infer_instance

/-- Closed-form Kullback-Leibler divergence expression
$D(\mathcal{CN}(0, \lambda_0) \| \mathcal{CN}(0, \lambda_1)) =
\ln(\lambda_1/\lambda_0) + \lambda_0/\lambda_1 - 1$ (`Robust_covert.tex:477-481`). -/
@[expose] noncomputable def klDivReal (lam0 lam1 : ℝ) : ℝ :=
  Real.log (lam1 / lam0) + lam0 / lam1 - 1

/-- Definitional expansion of `klDivReal`. -/
lemma klDivReal_def (lam0 lam1 : ℝ) :
    klDivReal lam0 lam1 = Real.log (lam1 / lam0) + lam0 / lam1 - 1 :=
  rfl

/-- Exact Kullback-Leibler divergence $D(p_0 \| p_1)$ between two circularly symmetric complex
Gaussian distributions $\mathcal{CN}(0, \lambda_0)$ and $\mathcal{CN}(0, \lambda_1)$ with
$\lambda_0, \lambda_1 > 0$ (`Robust_covert.tex:478`). -/
theorem toReal_klDiv_willieMeasure_eq {lam0 lam1 : ℝ} (h0 : 0 < lam0) (h1 : 0 < lam1) :
    (klDiv (willieMeasure lam0) (willieMeasure lam1)).toReal = klDivReal lam0 lam1 := by
  have hv0 : ∀ _ : Fin 2, Real.toNNReal (lam0 / 2) ≠ 0 := fun _ ↦
    (Real.toNNReal_pos.mpr (half_pos h0)).ne'
  have hv1 : ∀ _ : Fin 2, Real.toNNReal (lam1 / 2) ≠ 0 := fun _ ↦
    (Real.toNNReal_pos.mpr (half_pos h1)).ne'
  rw [willieMeasure_def, willieMeasure_def, toReal_klDiv_pi_gaussianReal _ _ hv0 hv1,
    klDivReal_def, Fin.sum_univ_two]
  simp only [Real.coe_toNNReal _ (half_pos h0).le, Real.coe_toNNReal _ (half_pos h1).le,
    sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  have hdiv1 : (lam1 / 2) / (lam0 / 2) = lam1 / lam0 := div_div_div_cancel_right₀ two_ne_zero _ _
  have hdiv2 : (lam0 / 2) / (lam1 / 2) = lam0 / lam1 := div_div_div_cancel_right₀ two_ne_zero _ _
  rw [hdiv1, hdiv2]
  ring

/-- `klDiv (willieMeasure lam0) (willieMeasure lam1)` is finite when $\lambda_0, \lambda_1 > 0$. -/
theorem klDiv_willieMeasure_ne_top {lam0 lam1 : ℝ} (h0 : 0 < lam0) (h1 : 0 < lam1) :
    klDiv (willieMeasure lam0) (willieMeasure lam1) ≠ ∞ := by
  have hv0 : ∀ _ : Fin 2, Real.toNNReal (lam0 / 2) ≠ 0 := fun _ ↦
    (Real.toNNReal_pos.mpr (half_pos h0)).ne'
  have hv1 : ∀ _ : Fin 2, Real.toNNReal (lam1 / 2) ≠ 0 := fun _ ↦
    (Real.toNNReal_pos.mpr (half_pos h1)).ne'
  rw [willieMeasure_def, willieMeasure_def]
  exact klDiv_pi_gaussianReal_ne_top _ _ hv0 hv1

/-- Nonnegativity of `klDivReal lam0 lam1` for $\lambda_0, \lambda_1 > 0$. -/
theorem klDivReal_nonneg {lam0 lam1 : ℝ} (h0 : 0 < lam0) (h1 : 0 < lam1) :
    0 ≤ klDivReal lam0 lam1 := by
  rw [← toReal_klDiv_willieMeasure_eq h0 h1]
  exact ENNReal.toReal_nonneg

/-- `klDivReal lam0 lam1 = 0` if and only if $\lambda_1 = \lambda_0$ for
$\lambda_0, \lambda_1 > 0$. -/
theorem klDivReal_eq_zero_iff {lam0 lam1 : ℝ} (h0 : 0 < lam0) (h1 : 0 < lam1) :
    klDivReal lam0 lam1 = 0 ↔ lam1 = lam0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [klDivReal_def, div_self h0.ne']⟩
  rw [klDivReal_def] at h
  set r : ℝ := lam1 / lam0
  have hr : 0 < r := div_pos h1 h0
  rw [← inv_div lam1 lam0] at h
  set s : ℝ := Real.sqrt r⁻¹
  have hs : 0 < s := Real.sqrt_pos.mpr (inv_pos.mpr hr)
  have hs_sq : s ^ 2 = r⁻¹ := Real.sq_sqrt (inv_pos.mpr hr).le
  have hlog_inv : Real.log r⁻¹ = r⁻¹ - 1 := by
    rw [Real.log_inv]
    linarith
  have hlog_s : Real.log r⁻¹ ≤ 2 * (s - 1) := by
    rw [← hs_sq, Real.log_pow]
    push_cast
    linarith [Real.log_le_sub_one_of_pos hs]
  have hsq : (s - 1) ^ 2 ≤ 0 := by
    calc (s - 1) ^ 2 = (s ^ 2 - 1) - 2 * (s - 1) := by ring
      _ ≤ 0 := by linarith
  have hs1 : s = 1 :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg (s - 1))))
  have hr_inv1 : r⁻¹ = 1 := by rw [← hs_sq, hs1, one_pow]
  have hr1 : r = 1 := inv_eq_one.mp hr_inv1
  exact (div_eq_one_iff_eq h0.ne').mp hr1

end WillieLikelihoodAndKL

section PinskerCovertness

variable {α : Type*} [MeasurableSpace α]

/-- Willie's total detection error probability
$\xi = \Pr(\mathcal{D}_1 \mid \mathcal{H}_0) + \Pr(\mathcal{D}_0 \mid \mathcal{H}_1)$
for a measurable decision region $D_1$ (`Robust_covert.tex:227-230`). -/
@[expose] noncomputable def detectionErrorProb (μ ν : Measure α) (D₁ : Set α) : ℝ :=
  μ.real D₁ + ν.real D₁ᶜ

/-- Definitional expansion of `detectionErrorProb`. -/
lemma detectionErrorProb_def (μ ν : Measure α) (D₁ : Set α) :
    detectionErrorProb μ ν D₁ = μ.real D₁ + ν.real D₁ᶜ :=
  rfl

/-- Identity $\xi = 1 - (\nu(D_1) - \mu(D_1))$ for probability measures
(`Robust_covert.tex:456-459`). -/
lemma detectionErrorProb_eq_one_sub (μ ν : Measure α) [IsProbabilityMeasure ν]
    {D₁ : Set α} (hD : MeasurableSet D₁) :
    detectionErrorProb μ ν D₁ = 1 - (ν.real D₁ - μ.real D₁) := by
  have hunion : ν.real D₁ + ν.real D₁ᶜ = 1 := by
    rw [← measureReal_union disjoint_compl_right hD.compl, Set.union_compl_self, probReal_univ]
  rw [detectionErrorProb_def]
  linarith

/-- Statistical total variation distance $V_T(p_0, p_1) = \frac{1}{2} \|p_0 - p_1\|_1 \in [0, 1]$
(`Cover_2003_Elements`, `Robust_covert.tex:456-461`); Mathlib's `MeasureTheory.tvDist` is
$2 V_T$. -/
@[expose] noncomputable def totalVarDist (μ ν : Measure α) : ℝ :=
  (1 / 2 : ℝ) * tvDist μ ν

/-- Definitional expansion of `totalVarDist`. -/
lemma totalVarDist_def (μ ν : Measure α) :
    totalVarDist μ ν = (1 / 2 : ℝ) * tvDist μ ν :=
  rfl

/-- Total variation lower bound $\xi \ge 1 - V_T(p_0, p_1)$ for any measurable detector
(`Robust_covert.tex:456-461`). -/
theorem one_sub_totalVarDist_le_detectionErrorProb (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {D₁ : Set α} (hD : MeasurableSet D₁) :
    1 - totalVarDist μ ν ≤ detectionErrorProb μ ν D₁ := by
  rw [detectionErrorProb_eq_one_sub μ ν hD]
  have hmem : ENNReal.ofReal (tvDist μ ν) = etvDist μ ν := ofReal_tvDist μ ν
  have hiff : ∀ A, MeasurableSet A →
      ν A ≤ μ A + ENNReal.ofReal (totalVarDist μ ν) := by
    rw [← etvDist_le_two_mul_iff (μ := ν) (ν := μ) (by simp), etvDist_comm, ← hmem,
      ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), totalVarDist_def]
    exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)
  have hD' := hiff D₁ hD
  have hreal : ν.real D₁ ≤ μ.real D₁ + totalVarDist μ ν := by
    have hnn : 0 ≤ totalVarDist μ ν := mul_nonneg (by norm_num) tvDist_nonneg
    have hfin1 : ν D₁ ≠ ⊤ := measure_ne_top ν D₁
    have hfin2 : μ D₁ + ENNReal.ofReal (totalVarDist μ ν) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨measure_ne_top μ D₁, ENNReal.ofReal_ne_top⟩
    have hto := (ENNReal.toReal_le_toReal hfin1 hfin2).mpr hD'
    rwa [ENNReal.toReal_add (measure_ne_top μ D₁) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hnn] at hto
  linarith

/-- Pinsker's inequality $V_T(p_0, p_1) \le \sqrt{\frac{1}{2} D(p_0 \| p_1)}$
(`Robust_covert.tex:465-470`). -/
theorem totalVarDist_le_sqrt_half_klDiv (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hfin : klDiv μ ν ≠ ∞) :
    totalVarDist μ ν ≤ Real.sqrt (2⁻¹ * (klDiv μ ν).toReal) := by
  have hpinsker := TauCeti.etvDist_sq_le_two_mul_klDiv (μ := μ) (ν := ν)
  have htv : etvDist μ ν ^ 2 = ENNReal.ofReal (tvDist μ ν ^ 2) := by
    rw [← ofReal_tvDist μ ν, sq, sq, ENNReal.ofReal_mul tvDist_nonneg]
  rw [htv, ENNReal.ofReal_le_iff_le_toReal (ENNReal.mul_ne_top (by norm_num) hfin),
    ENNReal.toReal_mul] at hpinsker
  have hsq : (totalVarDist μ ν) ^ 2 ≤ 2⁻¹ * (klDiv μ ν).toReal := by
    rw [totalVarDist_def]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    nlinarith
  calc totalVarDist μ ν
      = Real.sqrt ((totalVarDist μ ν) ^ 2) :=
        (Real.sqrt_sq (mul_nonneg (by norm_num) tvDist_nonneg)).symm
    _ ≤ Real.sqrt (2⁻¹ * (klDiv μ ν).toReal) := Real.sqrt_le_sqrt hsq

/-- Symmetric Pinsker inequality $V_T(p_0, p_1) \le \sqrt{\frac{1}{2} D(p_1 \| p_0)}$
(`Robust_covert.tex:465-470`). -/
theorem totalVarDist_le_sqrt_half_klDiv_symm (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hfin : klDiv ν μ ≠ ∞) :
    totalVarDist μ ν ≤ Real.sqrt (2⁻¹ * (klDiv ν μ).toReal) := by
  rw [totalVarDist_def, tvDist_comm, ← totalVarDist_def]
  exact totalVarDist_le_sqrt_half_klDiv ν μ hfin

/-- Pinsker lower bound $\xi \ge 1 - \sqrt{\frac{1}{2} D(p_0 \| p_1)}$ for any measurable
detector (`Robust_covert.tex:456-470`). -/
theorem one_sub_sqrt_half_klDiv_le_detectionErrorProb (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hfin : klDiv μ ν ≠ ∞)
    {D₁ : Set α} (hD : MeasurableSet D₁) :
    1 - Real.sqrt (2⁻¹ * (klDiv μ ν).toReal) ≤ detectionErrorProb μ ν D₁ := by
  rw [detectionErrorProb_eq_one_sub μ ν hD]
  have hpinsker := TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := μ) (ν := ν) hD
  have hle : 2 * (μ.real D₁ - ν.real D₁) ^ 2 ≤ (klDiv μ ν).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfin).mp hpinsker
  have hsq : (ν.real D₁ - μ.real D₁) ^ 2 ≤ 2⁻¹ * (klDiv μ ν).toReal := by
    have : (ν.real D₁ - μ.real D₁) ^ 2 = (μ.real D₁ - ν.real D₁) ^ 2 := by ring
    linarith
  have habs : ν.real D₁ - μ.real D₁ ≤ Real.sqrt (2⁻¹ * (klDiv μ ν).toReal) := by
    calc ν.real D₁ - μ.real D₁ ≤ |ν.real D₁ - μ.real D₁| := le_abs_self _
      _ = Real.sqrt ((ν.real D₁ - μ.real D₁) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (2⁻¹ * (klDiv μ ν).toReal) := Real.sqrt_le_sqrt hsq
  linarith

/-- Symmetric Pinsker lower bound $\xi \ge 1 - \sqrt{\frac{1}{2} D(p_1 \| p_0)}$ for any
measurable detector (`Robust_covert.tex:456-470`). -/
theorem one_sub_sqrt_half_klDiv_symm_le_detectionErrorProb (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hfin : klDiv ν μ ≠ ∞)
    {D₁ : Set α} (hD : MeasurableSet D₁) :
    1 - Real.sqrt (2⁻¹ * (klDiv ν μ).toReal) ≤ detectionErrorProb μ ν D₁ := by
  rw [detectionErrorProb_eq_one_sub μ ν hD]
  have hpinsker := TauCeti.two_mul_sq_measureReal_sub_le_klDiv (μ := ν) (ν := μ) hD
  have hle : 2 * (ν.real D₁ - μ.real D₁) ^ 2 ≤ (klDiv ν μ).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal hfin).mp hpinsker
  have hsq : (ν.real D₁ - μ.real D₁) ^ 2 ≤ 2⁻¹ * (klDiv ν μ).toReal := by linarith
  have habs : ν.real D₁ - μ.real D₁ ≤ Real.sqrt (2⁻¹ * (klDiv ν μ).toReal) := by
    calc ν.real D₁ - μ.real D₁ ≤ |ν.real D₁ - μ.real D₁| := le_abs_self _
      _ = Real.sqrt ((ν.real D₁ - μ.real D₁) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (2⁻¹ * (klDiv ν μ).toReal) := Real.sqrt_le_sqrt hsq
  linarith

/-- Covertness guarantee $\xi \ge 1 - \varepsilon$ from $D(p_0 \| p_1) \le 2\varepsilon^2$
(`Robust_covert.tex:485-490`). -/
theorem covertness_of_klDiv_le (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hfin : klDiv μ ν ≠ ∞)
    {ε : ℝ} (hε : 0 ≤ ε) (hkl : (klDiv μ ν).toReal ≤ 2 * ε ^ 2)
    {D₁ : Set α} (hD : MeasurableSet D₁) :
    1 - ε ≤ detectionErrorProb μ ν D₁ := by
  have h1 := one_sub_sqrt_half_klDiv_le_detectionErrorProb μ ν hfin hD
  have h2 : Real.sqrt (2⁻¹ * (klDiv μ ν).toReal) ≤ ε := by
    calc Real.sqrt (2⁻¹ * (klDiv μ ν).toReal)
        ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = ε := Real.sqrt_sq hε
  linarith

/-- Covertness guarantee $\xi \ge 1 - \varepsilon$ from $D(p_1 \| p_0) \le 2\varepsilon^2$
(`Robust_covert.tex:485-490`). -/
theorem covertness_of_klDiv_symm_le (μ ν : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (hfin : klDiv ν μ ≠ ∞)
    {ε : ℝ} (hε : 0 ≤ ε) (hkl : (klDiv ν μ).toReal ≤ 2 * ε ^ 2)
    {D₁ : Set α} (hD : MeasurableSet D₁) :
    1 - ε ≤ detectionErrorProb μ ν D₁ := by
  have h1 := one_sub_sqrt_half_klDiv_symm_le_detectionErrorProb μ ν hfin hD
  have h2 : Real.sqrt (2⁻¹ * (klDiv ν μ).toReal) ≤ ε := by
    calc Real.sqrt (2⁻¹ * (klDiv ν μ).toReal)
        ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt (by linarith)
      _ = ε := Real.sqrt_sq hε
  linarith

end PinskerCovertness

section EllipsoidAndRankOneSDR

variable {N : ℕ}

/-- Ellipsoidal CSI estimation error region
$\mathcal{E}_w = \{ \Delta\mathbf{h}_w \in \mathbb{C}^N \mid
\mathrm{Re}(\Delta\mathbf{h}_w^H \mathbf{C}_w \Delta\mathbf{h}_w) \le v_w \}$
(`Robust_covert.tex:523-526`). -/
@[expose] def ellipsoidalUncertaintySet (Cw : Matrix (Fin N) (Fin N) ℂ) (vw : ℝ) :
    Set (Fin N → ℂ) :=
  {dhw | (star dhw ⬝ᵥ Cw *ᵥ dhw).re ≤ vw}

/-- Membership characterization for `ellipsoidalUncertaintySet`. -/
@[simp]
lemma mem_ellipsoidalUncertaintySet_iff (Cw : Matrix (Fin N) (Fin N) ℂ) (vw : ℝ)
    (dhw : Fin N → ℂ) :
    dhw ∈ ellipsoidalUncertaintySet Cw vw ↔ (star dhw ⬝ᵥ Cw *ᵥ dhw).re ≤ vw :=
  Iff.rfl

/-- Real part of the quadratic form $\mathbf{h}^H \mathbf{W} \mathbf{h} =
\mathrm{Tr}(\mathbf{h}^H \mathbf{W} \mathbf{h})$ used in semidefinite relaxations. -/
@[expose] def quadFormTrace (h : Fin N → ℂ) (W : Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  (star h ⬝ᵥ W *ᵥ h).re

/-- Definitional expansion of `quadFormTrace`. -/
lemma quadFormTrace_def (h : Fin N → ℂ) (W : Matrix (Fin N) (Fin N) ℂ) :
    quadFormTrace h W = (star h ⬝ᵥ W *ᵥ h).re :=
  rfl

/-- `quadFormTrace` is nonnegative for any positive semidefinite matrix `W`. -/
lemma quadFormTrace_nonneg (h : Fin N → ℂ) {W : Matrix (Fin N) (Fin N) ℂ} (hW : W.PosSemidef) :
    0 ≤ quadFormTrace h W := by
  rw [quadFormTrace_def]
  exact (RCLike.nonneg_iff.mp (hW.dotProduct_mulVec_nonneg h)).1

/-- Rank-one lifting identity
$\mathrm{Tr}(\mathbf{h}^H (\mathbf{w}\mathbf{w}^H) \mathbf{h}) = |\mathbf{h}^H \mathbf{w}|^2$
(`Robust_covert.tex:582-591`). -/
@[simp]
theorem quadFormTrace_vecMulVec (h w : Fin N → ℂ) :
    quadFormTrace h (Matrix.vecMulVec w (star w)) = channelGain h w := by
  rw [quadFormTrace_def, channelGain_def, channelInner_def]
  have hprod : star h ⬝ᵥ Matrix.vecMulVec w (star w) *ᵥ h =
      (star h ⬝ᵥ w) * star (star h ⬝ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply,
      star_sum, star_mul', star_star]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hprod, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]

/-- Trace of the rank-one outer product $\mathbf{w}\mathbf{w}^H$ equals $\|\mathbf{w}\|^2$. -/
theorem trace_vecMulVec_self_star (w : Fin N → ℂ) :
    (Matrix.vecMulVec w (star w)).trace.re = vecNormSq w := by
  simp [Matrix.trace, Matrix.vecMulVec_apply, Complex.mul_conj, vecNormSq_def]

/-- Every rank-one outer product $\mathbf{W} = \mathbf{w}\mathbf{w}^H$ is positive semidefinite
and has matrix rank at most $1$ (`Robust_covert.tex:575-580`). -/
theorem outerSelf_posSemidef_and_rank_le_one (w : Fin N → ℂ) :
    (Matrix.vecMulVec w (star w)).PosSemidef ∧ (Matrix.vecMulVec w (star w)).rank ≤ 1 := by
  refine ⟨Matrix.posSemidef_vecMulVec_self_star w, ?_⟩
  rw [Matrix.rank]
  calc Module.finrank ℂ (LinearMap.range (Matrix.vecMulVec w (star w)).mulVecLin)
      ≤ Module.finrank ℂ (Submodule.span ℂ ({w} : Set (Fin N → ℂ))) := by
        apply Submodule.finrank_mono
        rintro _ ⟨x, rfl⟩
        refine Submodule.mem_span_singleton.mpr ⟨star w ⬝ᵥ x, ?_⟩
        ext i
        simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, mul_comm, mul_left_comm,
          Finset.mul_sum]
    _ ≤ 1 := by simpa using finrank_span_le_card ({w} : Set (Fin N → ℂ))

/-- Rank-one recovery for semidefinite relaxation (`Robust_covert.tex:575-580`): any positive
semidefinite matrix $\mathbf{W} \succeq \mathbf{0}$ of rank $1$ factors as
$\mathbf{W} = \mathbf{w}\mathbf{w}^H$ for some $\mathbf{w} \in \mathbb{C}^N$. -/
theorem exists_vec_outerSelf_of_posSemidef_rank_one {W : Matrix (Fin N) (Fin N) ℂ}
    (hW : W.PosSemidef) (hrank : W.rank = 1) :
    ∃ w : Fin N → ℂ, W = Matrix.vecMulVec w (star w) := by
  classical
  have hfin1 : Module.finrank ℂ (LinearMap.range W.mulVecLin) = 1 := by
    simpa [Matrix.rank] using hrank
  obtain ⟨b⟩ := (finrank_eq_one_iff (K := ℂ) (V := LinearMap.range W.mulVecLin) Unit).mp hfin1
  let v : Fin N → ℂ := (b ()).1
  have hv0 : v ≠ 0 := Subtype.coe_ne_coe.mpr (b.ne_zero ())
  have hcol : ∀ j : Fin N, ∃ c : ℂ, W.col j = c • v := fun j ↦ by
    have hj_mem : W.col j ∈ LinearMap.range W.mulVecLin :=
      ⟨Pi.single j 1, by simp [Matrix.mulVec_single]⟩
    refine ⟨b.repr ⟨W.col j, hj_mem⟩ (), ?_⟩
    have hrepr := b.sum_repr ⟨W.col j, hj_mem⟩
    simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at hrepr
    exact (congrArg Subtype.val hrepr).symm
  choose u hu using hcol
  have hW_vu : W = Matrix.vecMulVec v u := by
    ext i j
    have hij := congrFun (hu j) i
    simpa [Matrix.col_apply, Matrix.vecMulVec_apply, mul_comm] using hij
  have hHerm : Matrix.vecMulVec v u = Matrix.vecMulVec (star u) (star v) := by
    calc Matrix.vecMulVec v u = W := hW_vu.symm
      _ = Wᴴ := hW.isHermitian.symm
      _ = (Matrix.vecMulVec v u)ᴴ := by rw [hW_vu]
      _ = Matrix.vecMulVec (star u) (star v) := by
        ext i j; simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv0
  let α : ℂ := star (u i₀) / v i₀
  have hu_eq : u = α • star v := by
    ext j
    have h1 := congrFun (congrFun hHerm i₀) j
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul, α] at h1 ⊢
    rw [div_mul_eq_mul_div, eq_div_iff hi₀]
    linear_combination h1
  have hW_α : W = α • Matrix.vecMulVec v (star v) := by
    rw [hW_vu, hu_eq]
    ext i j; simp [Matrix.vecMulVec_apply, mul_left_comm]
  have hquad_nn : 0 ≤ (star v ⬝ᵥ W *ᵥ v) := hW.dotProduct_mulVec_nonneg v
  have hv_norm_pos : 0 < ∑ i, Complex.normSq (v i) :=
    Finset.sum_pos' (fun _ _ ↦ Complex.normSq_nonneg _) ⟨i₀, Finset.mem_univ i₀,
      Complex.normSq_pos.mpr hi₀⟩
  have hquad_eq : star v ⬝ᵥ W *ᵥ v = α * (((∑ i, Complex.normSq (v i)) ^ 2 : ℝ) : ℂ) := by
    rw [hW_α]
    have hinner : star v ⬝ᵥ v = ((∑ i, Complex.normSq (v i) : ℝ) : ℂ) := by
      simp [dotProduct, Complex.conj_mul', Complex.normSq_eq_norm_sq]
    have hmulv : (α • Matrix.vecMulVec v (star v)) *ᵥ v =
        (α * (star v ⬝ᵥ v)) • v := by
      ext i
      simp [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, mul_comm, mul_left_comm,
        Finset.mul_sum]
    rw [hmulv, dotProduct_smul, smul_eq_mul, hinner]
    push_cast
    ring
  rw [hquad_eq] at hquad_nn
  have hsq_pos : (0 : ℝ) < (∑ i, Complex.normSq (v i)) ^ 2 := sq_pos_of_pos hv_norm_pos
  obtain ⟨hprod_re, hprod_im⟩ := RCLike.nonneg_iff.mp hquad_nn
  simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, Complex.mul_im, zero_add] at hprod_re hprod_im
  have hα_re : 0 ≤ α.re := nonneg_of_mul_nonneg_left hprod_re hsq_pos
  have hα_im : α.im = 0 := (mul_eq_zero.mp hprod_im).resolve_right hsq_pos.ne'
  refine ⟨(Real.sqrt α.re : ℂ) • v, ?_⟩
  ext i j
  have hα_eq : α = (α.re : ℂ) := Complex.ext rfl hα_im
  simp only [hW_α, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, Pi.star_apply,
    smul_eq_mul, Complex.star_def]
  calc α * (v i * (starRingEnd ℂ) (v j))
      = (α.re : ℂ) * (v i * (starRingEnd ℂ) (v j)) := by rw [← hα_eq]
    _ = ((Real.sqrt α.re ^ 2 : ℝ) : ℂ) * (v i * (starRingEnd ℂ) (v j)) := by
      rw [Real.sq_sqrt hα_re]
    _ = (Real.sqrt α.re : ℂ) * v i * (starRingEnd ℂ) ((Real.sqrt α.re : ℂ) * v j) := by
      rw [map_mul, Complex.conj_ofReal]
      push_cast
      ring

end EllipsoidAndRankOneSDR

end Papers.arxiv_2103_16786
