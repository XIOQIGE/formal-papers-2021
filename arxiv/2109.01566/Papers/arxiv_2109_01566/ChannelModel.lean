module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luca Barletta, Alex Dytso, "Scalar Gaussian
   Wiretap Channel: Properties of the Support Size of the Secrecy-Capacity-Achieving
   Distribution", arXiv:2109.01566 (v1), https://arxiv.org/abs/2109.01566. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import PaperLib.Statistics.Bayesian.SmoothedNegentropy
public import PaperLib.Statistics.Bayesian.TweedieFreeEnergy
public import Mathlib.Data.Set.Card
public import Mathlib.MeasureTheory.Measure.Support

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Scalar Gaussian Wiretap Channel Model and Canonical Information-Theoretic Bridge

This module formalizes the scalar Gaussian wiretap channel model, mutual-information and
secrecy-capacity functionals, and their canonical equivalence with `InformationTheory` Markov-kernel
and conditional mutual information from Section I of Barletta and Dytso, *Scalar Gaussian Wiretap
Channel: Properties of the Support Size of the Secrecy-Capacity-Achieving Distribution*
(`arXiv:2109.01566v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2109_01566.support_eq_setOf_forall_isOpen`, `IsAmplitudeConstrained`,
  `isAmplitudeConstrained_iff_measure_compl_eq_zero`, `IsAmplitudeConstrained.memLp_id_two`,
  `IsAmplitudeConstrained.integral_sq_le`, `IsAmplitudeConstrained.ae_abs_le`: topological support
  characterization, amplitude constraint $|X| \le \mathsf{A}$, and second-moment bounds.
- `Papers.arxiv_2109_01566.gaussianPDF`, `wiretapOutputPDF`, `condOutputKL`,
  `channelMutualInfoGaussian`, `secrecyRate`, `secrecyCapacity`, `IsSecrecyCapacityAchieving`:
  zero-mean Gaussian noise density $\phi_\sigma$, marginal output density $f_Y$, conditional output
  relative entropy, channel mutual information, secrecy rate, secrecy capacity, and optimality.
- `Papers.arxiv_2109_01566.scalarGaussianKernel`,
  `Papers.arxiv_2109_01566.comp_scalarGaussianKernel_eq_withDensity`,
  `Papers.arxiv_2109_01566.toReal_klDiv_scalarGaussianKernel_eq_condOutputKL`,
  `Papers.arxiv_2109_01566.channelMutualInfo_scalarGaussianKernel_eq_ofReal`,
  `Papers.arxiv_2109_01566.map_add_eq_compProd_scalarGaussianKernel`,
  `Papers.arxiv_2109_01566.wiretap_degraded_secrecyRate_eq_toReal_condMutualInfoRV`:
  canonical bridge to `InformationTheory.awgnKernel`, `InformationTheory.channelMutualInfo`, and
  `InformationTheory.condMutualInfoRV` establishing Eqs. (1)–(4) of `arxiv.tex`.

## Source correspondence

- `arxiv.tex`, Section I (lines 224–262):
  `support_eq_setOf_forall_isOpen` (eq. (5)), `IsAmplitudeConstrained`, `gaussianPDF`,
  `wiretapOutputPDF`, `condOutputKL`, `channelMutualInfoGaussian`, `secrecyRate`,
  `secrecyCapacity` (eq. `\label{eq:Secracy_CAP}`), `IsSecrecyCapacityAchieving`, and
  `wiretap_degraded_secrecyRate_eq_toReal_condMutualInfoRV` (eqs. (1)–(4)).

## Formalization Notes

None in the scope of this module.
-/

public section

open MeasureTheory ProbabilityTheory Filter Set TauCeti.Probability
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2109_01566

/-! ### 1. Measure Support and Amplitude-Constrained Input Distributions -/

section AmplitudeConstrained

/-- Open-neighborhood characterization of the topological support $\mathsf{supp}(P_X)$ of a real
Borel measure $P_X$ (eq. (5)). -/
theorem support_eq_setOf_forall_isOpen (P_X : Measure ℝ) :
    P_X.support = {x : ℝ | ∀ D : Set ℝ, x ∈ D → IsOpen D → 0 < P_X D} :=
  Measure.support_eq_forall_isOpen

/-- An input distribution $P_X$ on $\mathbb{R}$ satisfies the peak-power (amplitude) constraint
$|X| \le A$ if $P_X$ is a probability measure with $\mathsf{supp}(P_X) \subseteq [-A, A]$. -/
@[expose] def IsAmplitudeConstrained (P_X : Measure ℝ) (A : ℝ) : Prop :=
  IsProbabilityMeasure P_X ∧ P_X.support ⊆ Set.Icc (-A) A

/-- Definitional unfolding of `IsAmplitudeConstrained`. -/
lemma isAmplitudeConstrained_def (P_X : Measure ℝ) (A : ℝ) :
    IsAmplitudeConstrained P_X A = (IsProbabilityMeasure P_X ∧ P_X.support ⊆ Set.Icc (-A) A) :=
  rfl

/-- Characterization of `IsAmplitudeConstrained`. -/
@[simp, grind =] lemma isAmplitudeConstrained_iff (P_X : Measure ℝ) (A : ℝ) :
    IsAmplitudeConstrained P_X A ↔ IsProbabilityMeasure P_X ∧ P_X.support ⊆ Set.Icc (-A) A :=
  Iff.rfl

/-- An amplitude-constrained input measure is a probability measure. -/
lemma IsAmplitudeConstrained.isProbabilityMeasure {P_X : Measure ℝ} {A : ℝ}
    (h : IsAmplitudeConstrained P_X A) : IsProbabilityMeasure P_X := h.1

/-- The topological support of an amplitude-constrained input measure lies in $[-A, A]$. -/
lemma IsAmplitudeConstrained.support_subset {P_X : Measure ℝ} {A : ℝ}
    (h : IsAmplitudeConstrained P_X A) : P_X.support ⊆ Set.Icc (-A) A := h.2

/-- Equivalence between support inclusion in $[-A, A]$ and vanishing measure outside $[-A, A]$. -/
theorem isAmplitudeConstrained_iff_measure_compl_eq_zero (P_X : Measure ℝ) (A : ℝ) :
    IsAmplitudeConstrained P_X A ↔ IsProbabilityMeasure P_X ∧ P_X (Set.Icc (-A) A)ᶜ = 0 := by
  refine and_congr_right fun _ ↦ ⟨fun h ↦ measure_mono_null (Set.compl_subset_compl.mpr h)
    Measure.measure_compl_support, fun h ↦ Measure.support_subset_of_isClosed isClosed_Icc h⟩

/-- Any amplitude bound $A$ admitting an amplitude-constrained distribution satisfies $0 \le A$. -/
lemma IsAmplitudeConstrained.nonneg {P_X : Measure ℝ} {A : ℝ}
    (h : IsAmplitudeConstrained P_X A) : 0 ≤ A := by
  have := h.1; obtain ⟨x, hx⟩ := Measure.nonempty_support (NeZero.ne P_X)
  linarith [(h.2 hx).1, (h.2 hx).2]

/-- Under an amplitude-constrained distribution $P_X$, almost every $x$ lies in $[-A, A]$. -/
lemma IsAmplitudeConstrained.ae_mem_Icc {P_X : Measure ℝ} {A : ℝ}
    (h : IsAmplitudeConstrained P_X A) : ∀ᵐ x ∂P_X, x ∈ Set.Icc (-A) A :=
  Filter.eventually_of_mem Measure.support_mem_ae fun _ hx ↦ h.2 hx

/-- Under an amplitude-constrained distribution $P_X$, $|x| \le A$ holds $P_X$-a.e. -/
theorem IsAmplitudeConstrained.ae_abs_le {P_X : Measure ℝ} {A : ℝ}
    (h : IsAmplitudeConstrained P_X A) : ∀ᵐ x ∂P_X, |x| ≤ A :=
  h.ae_mem_Icc.mono fun _ hx ↦ abs_le.mpr hx

/-- Under an amplitude-constrained distribution $P_X$, $x^2 \le A^2$ holds $P_X$-a.e. -/
lemma IsAmplitudeConstrained.ae_sq_le {P_X : Measure ℝ} {A : ℝ}
    (h : IsAmplitudeConstrained P_X A) : ∀ᵐ x ∂P_X, x ^ 2 ≤ A ^ 2 :=
  h.ae_abs_le.mono fun x hx ↦ by nlinarith [h.nonneg, sq_abs x, abs_nonneg x]

/-- Every amplitude-constrained input distribution belongs to $L^2(P_X)$ (`MemLp id 2 P_X`). -/
theorem IsAmplitudeConstrained.memLp_id_two {P_X : Measure ℝ} {A : ℝ}
    (h : IsAmplitudeConstrained P_X A) : MemLp id 2 P_X := by
  have := h.1; exact MemLp.of_bound aestronglyMeasurable_id A
    (h.ae_abs_le.mono fun x hx ↦ by rwa [id_eq, Real.norm_eq_abs])

/-- For any amplitude-constrained input distribution $P_X$, $x \mapsto x^2$ is $P_X$-integrable. -/
lemma IsAmplitudeConstrained.integrable_sq {P_X : Measure ℝ} {A : ℝ}
    (h : IsAmplitudeConstrained P_X A) : Integrable (fun x : ℝ ↦ x ^ 2) P_X :=
  h.memLp_id_two.integrable_sq

/-- Second-moment bound $\int x^2\,\mathrm{d}P_X(x) \le A^2$ for amplitude-constrained $P_X$. -/
theorem IsAmplitudeConstrained.integral_sq_le {P_X : Measure ℝ} {A : ℝ}
    (h : IsAmplitudeConstrained P_X A) : ∫ x, x ^ 2 ∂P_X ≤ A ^ 2 := by
  have := h.1
  exact (integral_mono_ae h.integrable_sq (integrable_const (A ^ 2)) h.ae_sq_le).trans_eq
    (by simp)

/-- The topological support of a Dirac measure $\delta_a$ on $\mathbb{R}$ is $\{a\}$. -/
lemma support_dirac (a : ℝ) : (Measure.dirac a).support = {a} := by
  rw [Measure.support_eq_forall_isOpen]; ext x
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · by_contra hne
    have hpos := hx {a}ᶜ (Set.mem_compl_singleton_iff.mpr hne) isClosed_singleton.isOpen_compl
    rw [Measure.dirac_apply' a isClosed_singleton.isOpen_compl.measurableSet,
      Set.indicator_of_notMem (by simp)] at hpos
    exact lt_irrefl 0 hpos
  · rintro rfl D hxD hD
    rw [Measure.dirac_apply' x hD.measurableSet, Set.indicator_of_mem hxD]; exact zero_lt_one

/-- Scaling a measure by a nonzero scalar in $\mathbb{R}_{\ge 0}^\infty$ preserves its support. -/
lemma support_smul_of_ne_zero {c : ℝ≥0∞} (hc : c ≠ 0) (μ : Measure ℝ) :
    (c • μ).support = μ.support := by
  rw [Measure.support_eq_forall_isOpen, Measure.support_eq_forall_isOpen]; ext x
  simp only [Set.mem_ofPred_eq, smul_apply, smul_eq_mul, ENNReal.mul_pos_iff,
    pos_iff_ne_zero.mpr hc, true_and]

/-- A Dirac measure $\delta_x$ is amplitude-constrained by $A$ whenever $x \in [-A, A]$. -/
lemma isAmplitudeConstrained_dirac {x A : ℝ} (hx : x ∈ Set.Icc (-A) A) :
    IsAmplitudeConstrained (Measure.dirac x) A :=
  ⟨inferInstance, by rw [support_dirac, Set.singleton_subset_iff]; exact hx⟩

/-- For $A \ge 0$, the Dirac measure $\delta_0$ is amplitude-constrained by $A$. -/
lemma isAmplitudeConstrained_dirac_zero {A : ℝ} (hA : 0 ≤ A) :
    IsAmplitudeConstrained (Measure.dirac 0) A := isAmplitudeConstrained_dirac ⟨by linarith, hA⟩

/-- Convex combinations of amplitude-constrained probability measures are amplitude-constrained. -/
lemma isAmplitudeConstrained_smul_add_smul {P₀ P₁ : Measure ℝ} {A t : ℝ}
    (hP₀ : IsAmplitudeConstrained P₀ A) (hP₁ : IsAmplitudeConstrained P₁ A)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsAmplitudeConstrained (ENNReal.ofReal (1 - t) • P₀ + ENNReal.ofReal t • P₁) A := by
  rw [isAmplitudeConstrained_iff_measure_compl_eq_zero] at hP₀ hP₁ ⊢
  have := hP₀.1; have := hP₁.1
  refine ⟨⟨?_⟩, ?_⟩
  · simp only [FunLike.coe_add, Pi.add_apply, smul_apply, measure_univ, smul_eq_mul,
      mul_one, ← ENNReal.ofReal_add (sub_nonneg.mpr ht1) ht0, sub_add_cancel, ENNReal.ofReal_one]
  · simp only [FunLike.coe_add, Pi.add_apply, smul_apply, hP₀.2, hP₁.2, smul_zero, add_zero]

end AmplitudeConstrained

/-! ### 2. Gaussian Wiretap Channel Densities, Relative Entropy, Mutual Information, and Capacity -/

section ChannelDensitiesAndCapacity

/-- Strict positivity of $\sigma_2^2 - \sigma_1^2$ whenever $0 < \sigma_1 < \sigma_2$. -/
lemma sq_sub_sq_pos {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    0 < σ₂ ^ 2 - σ₁ ^ 2 := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  exact sub_pos.mpr (sq_lt_sq.mpr (by rwa [abs_of_pos hσ₁, abs_of_pos hσ₂]))

/-- Strict positivity of $1 / \sigma_1^2 - 1 / \sigma_2^2$ whenever $0 < \sigma_1 < \sigma_2$. -/
lemma one_div_sq_sub_one_div_sq_pos {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂) :
    0 < 1 / σ₁ ^ 2 - 1 / σ₂ ^ 2 := by
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  have hsq : σ₁ ^ 2 < σ₂ ^ 2 := sq_lt_sq.mpr (by rwa [abs_of_pos hσ₁, abs_of_pos hσ₂])
  exact sub_pos.mpr (one_div_lt_one_div_of_lt (sq_pos_of_pos hσ₁) hsq)

/-- Zero-mean Gaussian probability density function $\phi_\sigma(y)$ with variance $\sigma^2$. -/
@[expose] noncomputable def gaussianPDF (σ y : ℝ) : ℝ :=
  ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2).toNNReal y

/-- Definitional unfolding of `gaussianPDF`. -/
lemma gaussianPDF_def (σ y : ℝ) :
    gaussianPDF σ y = ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2).toNNReal y := rfl

/-- Evaluation of `gaussianPDF`. -/
@[simp, grind =] lemma gaussianPDF_apply (σ y : ℝ) :
    gaussianPDF σ y = ProbabilityTheory.gaussianPDFReal 0 (σ ^ 2).toNNReal y := rfl

/-- Explicit exponential formula for $\phi_\sigma(y)$ when $\sigma > 0$. -/
theorem gaussianPDF_of_pos {σ : ℝ} (hσ : 0 < σ) (y : ℝ) : gaussianPDF σ y =
      (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ * Real.exp (-y ^ 2 / (2 * σ ^ 2)) := by
  simpa [sub_zero] using ProbabilityTheory.gaussianPDFReal_toNNReal_of_pos (sq_pos_of_pos hσ) 0 y

/-- Nonnegativity of $\phi_\sigma(y)$. -/
lemma gaussianPDF_nonneg (σ y : ℝ) : 0 ≤ gaussianPDF σ y :=
  ProbabilityTheory.gaussianPDFReal_nonneg 0 (σ ^ 2).toNNReal y

/-- Strict positivity of $\phi_\sigma(y)$ for $\sigma > 0$. -/
theorem gaussianPDF_pos {σ : ℝ} (hσ : 0 < σ) (y : ℝ) : 0 < gaussianPDF σ y :=
  ProbabilityTheory.gaussianPDFReal_pos 0 (σ ^ 2).toNNReal y
    (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ)).ne'

/-- Upper bound $\phi_\sigma(y) \le (2\pi\sigma^2)^{-1/2}$ for $\sigma > 0$. -/
lemma gaussianPDF_le_inv_sqrt {σ : ℝ} (hσ : 0 < σ) (y : ℝ) :
    gaussianPDF σ y ≤ (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ := by
  rw [gaussianPDF_of_pos hσ]
  exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))

/-- Reflection symmetry $\phi_\sigma(-y) = \phi_\sigma(y)$ of the zero-mean Gaussian density. -/
theorem gaussianPDF_neg (σ y : ℝ) : gaussianPDF σ (-y) = gaussianPDF σ y :=
  gaussianPDFReal_zero_neg (σ ^ 2).toNNReal y

/-- Translation bridge relating `ProbabilityTheory.gaussianPDFReal` to `gaussianPDF σ (y - x)`. -/
theorem gaussianPDFReal_eq_gaussianPDF_sub (x σ y : ℝ) :
    ProbabilityTheory.gaussianPDFReal x (σ ^ 2).toNNReal y = gaussianPDF σ (y - x) := by
  simp only [gaussianPDF_def, gaussianPDFReal_def, sub_zero]

/-- Unit Lebesgue integral $\int_{\mathbb{R}} \phi_\sigma(y)\,\mathrm{d}y = 1$ for $\sigma > 0$. -/
theorem integral_gaussianPDF_eq_one {σ : ℝ} (hσ : 0 < σ) : ∫ y, gaussianPDF σ y = 1 :=
  ProbabilityTheory.integral_gaussianPDFReal_eq_one 0 (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ)).ne'

/-- Unit Lebesgue integral $\int_{\mathbb{R}} \phi_\sigma(y - x)\,\mathrm{d}y = 1$ for
$\sigma > 0$. -/
theorem integral_gaussianPDF_sub_eq_one {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    ∫ y, gaussianPDF σ (y - x) = 1 := by
  simp_rw [← gaussianPDFReal_eq_gaussianPDF_sub]
  exact ProbabilityTheory.integral_gaussianPDFReal_eq_one x
    (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ)).ne'

/-- Marginal output probability density function
$f_Y(y) = \int_{\mathbb{R}} \phi_\sigma(y - x)\,\mathrm{d}P_X(x)$ of a scalar Gaussian channel. -/
@[expose] noncomputable def wiretapOutputPDF (P_X : Measure ℝ) (σ y : ℝ) : ℝ :=
  ProbabilityTheory.gaussianSmoothedPDF P_X (σ ^ 2) y

/-- Definitional unfolding of `wiretapOutputPDF`. -/
lemma wiretapOutputPDF_def (P_X : Measure ℝ) (σ y : ℝ) :
    wiretapOutputPDF P_X σ y = ProbabilityTheory.gaussianSmoothedPDF P_X (σ ^ 2) y := rfl

/-- Evaluation of `wiretapOutputPDF`. -/
@[simp, grind =] lemma wiretapOutputPDF_apply (P_X : Measure ℝ) (σ y : ℝ) :
    wiretapOutputPDF P_X σ y = ProbabilityTheory.gaussianSmoothedPDF P_X (σ ^ 2) y := rfl

/-- Integral representation $f_Y(y) = \int \phi_\sigma(y - x)\,\mathrm{d}P_X(x)$. -/
theorem wiretapOutputPDF_eq_integral (P_X : Measure ℝ) (σ y : ℝ) :
    wiretapOutputPDF P_X σ y = ∫ x, gaussianPDF σ (y - x) ∂P_X := by
  simp_rw [wiretapOutputPDF_def, gaussianSmoothedPDF_def, gaussianPDFReal_eq_gaussianPDF_sub]

/-- Strict positivity $0 < f_Y(y)$ for any probability measure $P_X$ and $\sigma > 0$. -/
theorem wiretapOutputPDF_pos (P_X : Measure ℝ) [IsProbabilityMeasure P_X] {σ : ℝ} (hσ : 0 < σ)
    (y : ℝ) : 0 < wiretapOutputPDF P_X σ y :=
  ProbabilityTheory.gaussianSmoothedPDF_pos P_X (sq_pos_of_pos hσ) y

/-- Uniform upper bound $f_Y(y) \le (2\pi\sigma^2)^{-1/2}$ for any probability measure $P_X$ and
$\sigma > 0$. -/
theorem wiretapOutputPDF_le (P_X : Measure ℝ) [IsProbabilityMeasure P_X] {σ : ℝ} (hσ : 0 < σ)
    (y : ℝ) : wiretapOutputPDF P_X σ y ≤ (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ :=
  ProbabilityTheory.gaussianSmoothedPDF_le P_X (sq_pos_of_pos hσ) y

/-- Continuity of $y \mapsto f_Y(y)$ for any probability measure $P_X$ and $\sigma > 0$. -/
theorem continuous_wiretapOutputPDF (P_X : Measure ℝ) [IsProbabilityMeasure P_X] {σ : ℝ}
    (hσ : 0 < σ) : Continuous (wiretapOutputPDF P_X σ) := continuous_iff_continuousAt.mpr fun y ↦
    (ProbabilityTheory.hasDerivAt_gaussianSmoothedPDF P_X (sq_pos_of_pos hσ) y).continuousAt

/-- Lebesgue integrability of `wiretapOutputPDF` for any probability measure $P_X$ and
$\sigma > 0$. -/
theorem integrable_wiretapOutputPDF (P_X : Measure ℝ) [IsProbabilityMeasure P_X] {σ : ℝ}
    (hσ : 0 < σ) : Integrable (wiretapOutputPDF P_X σ) volume :=
  ProbabilityTheory.integrable_gaussianSmoothedPDF P_X (sq_pos_of_pos hσ)

/-- Unit Lebesgue integral $\int_{\mathbb{R}} f_Y(y)\,\mathrm{d}y = 1$ for any probability measure
$P_X$ and $\sigma > 0$. -/
theorem integral_wiretapOutputPDF_eq_one (P_X : Measure ℝ) [IsProbabilityMeasure P_X] {σ : ℝ}
    (hσ : 0 < σ) : ∫ y, wiretapOutputPDF P_X σ y = 1 :=
  ProbabilityTheory.integral_gaussianSmoothedPDF_eq_one P_X (sq_pos_of_pos hσ)

/-- Under a Dirac input $\delta_{x_0}$, the output density is $\phi_\sigma(y - x_0)$. -/
lemma wiretapOutputPDF_dirac (x₀ σ y : ℝ) :
    wiretapOutputPDF (Measure.dirac x₀) σ y = gaussianPDF σ (y - x₀) := by
  rw [wiretapOutputPDF_eq_integral, integral_dirac]

/-- Linearity of `wiretapOutputPDF` under convex combinations of finite input measures. -/
lemma wiretapOutputPDF_smul_add_smul (P₀ P₁ : Measure ℝ) [IsFiniteMeasure P₀] [IsFiniteMeasure P₁]
    {a b σ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hσ : 0 < σ) (y : ℝ) :
    wiretapOutputPDF (ENNReal.ofReal a • P₀ + ENNReal.ofReal b • P₁) σ y =
      a * wiretapOutputPDF P₀ σ y + b * wiretapOutputPDF P₁ σ y := by
  have hint₀ := ProbabilityTheory.integrable_gaussianPDFReal_left P₀ (sq_pos_of_pos hσ) y
  have hint₁ := ProbabilityTheory.integrable_gaussianPDFReal_left P₁ (sq_pos_of_pos hσ) y
  rw [wiretapOutputPDF_def, gaussianSmoothedPDF_def,
    integral_add_measure (hint₀.smul_measure ENNReal.ofReal_ne_top)
      (hint₁.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul, ← gaussianSmoothedPDF_def,
    ← gaussianSmoothedPDF_def, ← wiretapOutputPDF_def, ← wiretapOutputPDF_def]

/-- Conditional output relative entropy $\mathsf{D}(f_{Y|X}(\cdot|x) \| f_Y) = \int_{\mathbb{R}}
\phi_\sigma(y - x) \log\frac{\phi_\sigma(y - x)}{f_Y(y)}\,\mathrm{d}y$. -/
@[expose] noncomputable def condOutputKL (P_X : Measure ℝ) (σ x : ℝ) : ℝ :=
  ∫ y, gaussianPDF σ (y - x) * Real.log (gaussianPDF σ (y - x) / wiretapOutputPDF P_X σ y)

/-- Definitional unfolding of `condOutputKL`. -/
lemma condOutputKL_def (P_X : Measure ℝ) (σ x : ℝ) : condOutputKL P_X σ x =
      ∫ y, gaussianPDF σ (y - x) *
        Real.log (gaussianPDF σ (y - x) / wiretapOutputPDF P_X σ y) := rfl

/-- Quadratic envelope bound $|\log f_Y(y)| \le (\mathrm{smoothedLogDomConst} + 1)(1 + y^2)$. -/
lemma abs_log_wiretapOutputPDF_le (P_X : Measure ℝ) [IsProbabilityMeasure P_X]
    (hX : MemLp id 2 P_X) {σ : ℝ} (hσ : 0 < σ) (y : ℝ) : |Real.log (wiretapOutputPDF P_X σ y)| ≤
      (smoothedLogDomConst P_X (σ ^ 2) (σ ^ 2) + 1) * (1 + y ^ 2) := by
  have h1 := abs_log_gaussianSmoothedPDF_add_one_le P_X hX (sq_pos_of_pos hσ) le_rfl le_rfl y
  rw [← wiretapOutputPDF_def] at h1
  have h2 : |Real.log (wiretapOutputPDF P_X σ y)| ≤
      |Real.log (wiretapOutputPDF P_X σ y) + 1| + 1 := by
    simpa using abs_sub (Real.log (wiretapOutputPDF P_X σ y) + 1) 1
  nlinarith [sq_nonneg y]

/-- Nonnegativity of `smoothedLogDomConst P_X (σ ^ 2) (σ ^ 2) + 1`. -/
lemma smoothedLogDomConst_add_one_nonneg (P_X : Measure ℝ) [IsProbabilityMeasure P_X]
    (hX : MemLp id 2 P_X) {σ : ℝ} (hσ : 0 < σ) :
    0 ≤ smoothedLogDomConst P_X (σ ^ 2) (σ ^ 2) + 1 := by
  have h := abs_log_wiretapOutputPDF_le P_X hX hσ 0
  linarith [abs_nonneg (Real.log (wiretapOutputPDF P_X σ 0))]

/-- Lebesgue integrability of $(1 + y^2) \phi_\sigma(y - x)$ for $\sigma > 0$. -/
lemma integrable_one_add_sq_mul_gaussianPDF_sub {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    Integrable (fun y : ℝ ↦ (1 + y ^ 2) * gaussianPDF σ (y - x)) volume := by
  have hv : (σ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ)).ne'
  have hg : Integrable (fun y : ℝ ↦ 1 + y ^ 2) (gaussianReal x (σ ^ 2).toNNReal) :=
    (integrable_const 1).add (memLp_id_gaussianReal 2).integrable_sq
  exact ((integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv).mp hg).congr
    (ae_of_all _ fun y ↦ by dsimp only; rw [gaussianPDFReal_eq_gaussianPDF_sub, smul_eq_mul,
      mul_comm])

/-- Lebesgue integrability of $y \mapsto \phi_\sigma(y - x)$ for $\sigma > 0$. -/
lemma integrable_gaussianPDF_sub {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    Integrable (fun y ↦ gaussianPDF σ (y - x)) volume := by
  have hv : (σ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ)).ne'
  exact ((integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv).mp
    (integrable_const (1 : ℝ))).congr (ae_of_all _ fun y ↦ by
      dsimp only; rw [gaussianPDFReal_eq_gaussianPDF_sub, smul_eq_mul, mul_one])

/-- For any probability measure $P_X$ with `MemLp id 2 P_X` and $\sigma_2 > 0$,
$n \mapsto \log f_{Y_2}(y + n)$ is $\mathcal{N}(0, v)$-integrable. -/
lemma integrable_log_wiretapOutputPDF_add_gaussianReal (P_X : Measure ℝ)
    [IsProbabilityMeasure P_X] (hX : MemLp id 2 P_X) {σ₂ : ℝ} (hσ₂ : 0 < σ₂) (v : ℝ≥0) (y : ℝ) :
    Integrable (fun n ↦ Real.log (wiretapOutputPDF P_X σ₂ (y + n))) (gaussianReal 0 v) := by
  set C := smoothedLogDomConst P_X (σ₂ ^ 2) (σ₂ ^ 2) + 1
  have hC : 0 ≤ C := smoothedLogDomConst_add_one_nonneg P_X hX hσ₂
  have hdom : Integrable (fun n : ℝ ↦ C * (1 + 2 * y ^ 2 + 2 * n ^ 2)) (gaussianReal 0 v) :=
    ((integrable_const (1 + 2 * y ^ 2)).add
      ((memLp_id_gaussianReal 2).integrable_sq.const_mul 2)).const_mul C
  have hcont : Continuous (fun n ↦ Real.log (wiretapOutputPDF P_X σ₂ (y + n))) :=
    ((continuous_wiretapOutputPDF P_X hσ₂).comp (continuous_const.add continuous_id)).log
      fun n ↦ (wiretapOutputPDF_pos P_X hσ₂ (y + n)).ne'
  refine hdom.mono' hcont.measurable.aestronglyMeasurable (ae_of_all _ fun n ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (abs_log_wiretapOutputPDF_le P_X hX hσ₂ (y + n)).trans
    (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (y - n)]) hC)

/-- For any probability measure $P_X$ with finite second moment (`MemLp id 2 P_X`) and $\sigma_1,
\sigma_2 > 0$, $y \mapsto \phi_{\sigma_1}(y - x) \log f_{Y_2}(y + a)$ is integrable. -/
lemma integrable_gaussianPDF_mul_log_wiretapOutputPDF_shift (P_X : Measure ℝ)
    [IsProbabilityMeasure P_X] (hX : MemLp id 2 P_X) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (x a : ℝ) :
    Integrable (fun y ↦ gaussianPDF σ₁ (y - x) * Real.log (wiretapOutputPDF P_X σ₂ (y + a)))
      volume := by
  set C := smoothedLogDomConst P_X (σ₂ ^ 2) (σ₂ ^ 2) + 1
  have hC : 0 ≤ C := smoothedLogDomConst_add_one_nonneg P_X hX hσ₂
  have hcont : Continuous (fun y ↦
      gaussianPDF σ₁ (y - x) * Real.log (wiretapOutputPDF P_X σ₂ (y + a))) := by
    have hc1 : Continuous (fun y ↦ gaussianPDF σ₁ (y - x)) := by
      simp only [gaussianPDF_def, gaussianPDFReal_def]; fun_prop
    have hc2 : Continuous (fun y ↦ wiretapOutputPDF P_X σ₂ (y + a)) :=
      (continuous_wiretapOutputPDF P_X hσ₂).comp (continuous_id.add continuous_const)
    exact hc1.mul (hc2.log fun y ↦ (wiretapOutputPDF_pos P_X hσ₂ (y + a)).ne')
  refine ((integrable_one_add_sq_mul_gaussianPDF_sub hσ₁ x).const_mul
    (C * (2 + 2 * a ^ 2))).mono' hcont.measurable.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDF_nonneg _ _)]
  have hquad : 1 + (y + a) ^ 2 ≤ (2 + 2 * a ^ 2) * (1 + y ^ 2) := by
    nlinarith [sq_nonneg (y - a), sq_nonneg (a * y)]
  have hbound := (abs_log_wiretapOutputPDF_le P_X hX hσ₂ (y + a)).trans
    (mul_le_mul_of_nonneg_left hquad hC)
  exact (mul_le_mul_of_nonneg_left hbound (gaussianPDF_nonneg _ _)).trans_eq (by ring)

/-- For any probability measure $P_X$ with finite second moment (`MemLp id 2 P_X`) and $\sigma > 0$,
$y \mapsto \phi_\sigma(y - x) \log f_Y(y)$ is Lebesgue integrable. -/
lemma integrable_gaussianPDF_mul_log_wiretapOutputPDF (P_X : Measure ℝ) [IsProbabilityMeasure P_X]
    (hX : MemLp id 2 P_X) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    Integrable (fun y ↦ gaussianPDF σ (y - x) * Real.log (wiretapOutputPDF P_X σ y)) volume := by
  simpa using integrable_gaussianPDF_mul_log_wiretapOutputPDF_shift P_X hX hσ hσ x 0

private lemma integrable_sub_sq_mul_gaussianPDF_sub {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    Integrable (fun y ↦ (y - x) ^ 2 * gaussianPDF σ (y - x)) volume := by
  have hv : (σ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ)).ne'
  have hg : Integrable (fun y : ℝ ↦ (y - x) ^ 2) (gaussianReal x (σ ^ 2).toNNReal) :=
    ((memLp_id_gaussianReal 2).sub (memLp_const x)).integrable_sq
  exact ((integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv).mp hg).congr
    (ae_of_all _ fun y ↦ by dsimp only; rw [gaussianPDFReal_eq_gaussianPDF_sub, smul_eq_mul,
      mul_comm])

private lemma gaussianPDF_mul_log_gaussianPDF_eq {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    (fun y ↦ gaussianPDF σ (y - x) * Real.log (gaussianPDF σ (y - x))) =
      fun y ↦ -(1 / 2) * Real.log (2 * Real.pi * σ ^ 2) * gaussianPDF σ (y - x) -
        (1 / (2 * σ ^ 2)) * ((y - x) ^ 2 * gaussianPDF σ (y - x)) := by
  have h2π : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  ext y; rw [gaussianPDF_of_pos hσ (y - x),
    Real.log_mul (inv_ne_zero (Real.sqrt_pos.mpr h2π).ne') (Real.exp_pos _).ne',
    Real.log_inv, Real.log_sqrt h2π.le, Real.log_exp]; ring

/-- Lebesgue integrability of $y \mapsto \phi_\sigma(y - x) \log \phi_\sigma(y - x)$ for
$\sigma > 0$. -/
lemma integrable_gaussianPDF_mul_log_gaussianPDF {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    Integrable (fun y ↦ gaussianPDF σ (y - x) * Real.log (gaussianPDF σ (y - x))) volume := by
  rw [gaussianPDF_mul_log_gaussianPDF_eq hσ x]
  exact ((integrable_gaussianPDF_sub hσ x).const_mul _).sub
    ((integrable_sub_sq_mul_gaussianPDF_sub hσ x).const_mul _)

private lemma integral_gaussianPDF_mul_log_gaussianPDF {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    ∫ y, gaussianPDF σ (y - x) * Real.log (gaussianPDF σ (y - x)) =
      -(1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * σ ^ 2) := by
  have h2π : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  have hv : (σ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ)).ne'
  have h_var : ∫ y, (y - x) ^ 2 * gaussianPDF σ (y - x) = σ ^ 2 := by
    have hv_eq := variance_fun_id_gaussianReal (μ := x) (v := (σ ^ 2).toNNReal)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal,
      integral_gaussianReal_eq_integral_smul hv, Real.coe_toNNReal _ (sq_nonneg σ)] at hv_eq
    exact (integral_congr_ae (ae_of_all _ fun y ↦ by
      rw [← gaussianPDFReal_eq_gaussianPDF_sub, smul_eq_mul, mul_comm])).trans hv_eq
  rw [gaussianPDF_mul_log_gaussianPDF_eq hσ x,
    integral_sub ((integrable_gaussianPDF_sub hσ x).const_mul _)
      ((integrable_sub_sq_mul_gaussianPDF_sub hσ x).const_mul _),
    integral_const_mul, integral_const_mul, integral_gaussianPDF_sub_eq_one hσ x, h_var,
    show 2 * Real.pi * Real.exp 1 * σ ^ 2 = (2 * Real.pi * σ ^ 2) * Real.exp 1 by ring,
    Real.log_mul h2π.ne' (Real.exp_pos 1).ne', Real.log_exp]; field_simp [hσ.ne']; ring

/-- Differential-entropy decomposition of `condOutputKL` under finite second moment (`MemLp id 2
P_X`) and $\sigma > 0$. -/
theorem condOutputKL_eq_neg_half_log_sub_integral (P_X : Measure ℝ) [IsProbabilityMeasure P_X]
    (hX : MemLp id 2 P_X) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) : condOutputKL P_X σ x =
      -(1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * σ ^ 2) -
        ∫ y, gaussianPDF σ (y - x) * Real.log (wiretapOutputPDF P_X σ y) := by
  rw [condOutputKL_def, show (fun y ↦ gaussianPDF σ (y - x) *
        Real.log (gaussianPDF σ (y - x) / wiretapOutputPDF P_X σ y)) =
      fun y ↦ gaussianPDF σ (y - x) * Real.log (gaussianPDF σ (y - x)) -
        gaussianPDF σ (y - x) * Real.log (wiretapOutputPDF P_X σ y) by
      ext y; rw [Real.log_div (gaussianPDF_pos hσ _).ne' (wiretapOutputPDF_pos P_X hσ y).ne']; ring,
    integral_sub (integrable_gaussianPDF_mul_log_gaussianPDF hσ x)
      (integrable_gaussianPDF_mul_log_wiretapOutputPDF P_X hX hσ x),
    integral_gaussianPDF_mul_log_gaussianPDF hσ x]

/-- Differential-entropy decomposition of `condOutputKL` for an amplitude-constrained input
distribution $P_X$ and $\sigma > 0$. -/
theorem IsAmplitudeConstrained.condOutputKL_eq {P_X : Measure ℝ} {A σ : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ : 0 < σ) (x : ℝ) : condOutputKL P_X σ x =
      -(1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * σ ^ 2) -
        ∫ y, gaussianPDF σ (y - x) * Real.log (wiretapOutputPDF P_X σ y) := by
  have := hP.1; exact condOutputKL_eq_neg_half_log_sub_integral P_X hP.memLp_id_two hσ x

/-- Under a Dirac input distribution $\delta_{x_0}$, $\mathsf{D}(f_{Y|X}(\cdot|x_0) \| f_Y) = 0$. -/
@[simp, grind =]
lemma condOutputKL_dirac_self (x₀ σ : ℝ) : condOutputKL (Measure.dirac x₀) σ x₀ = 0 := by
  rw [condOutputKL_def]; refine integral_eq_zero_of_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only [Pi.zero_apply]; rw [wiretapOutputPDF_dirac]
  by_cases h : gaussianPDF σ (y - x₀) = 0
  · rw [h, zero_mul]
  · rw [div_self h, Real.log_one, mul_zero]

private lemma gaussianPDF_sub_le_of_abs_sub_le_one {σ x₀ x : ℝ} (hσ : 0 < σ) (hx : |x - x₀| ≤ 1)
    (y : ℝ) : gaussianPDF σ (y - x) ≤
      Real.sqrt 2 * Real.exp (1 / (2 * σ ^ 2)) * gaussianPDF (Real.sqrt 2 * σ) (y - x₀) := by
  have hσ2 : 0 < Real.sqrt 2 * σ := by positivity
  rw [gaussianPDF_of_pos hσ, gaussianPDF_of_pos hσ2]
  have hsqrt : (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ =
      Real.sqrt 2 * (Real.sqrt (2 * Real.pi * (Real.sqrt 2 * σ) ^ 2))⁻¹ := by
    rw [mul_pow, Real.sq_sqrt zero_le_two,
      show 2 * Real.pi * (2 * σ ^ 2) = 2 * (2 * Real.pi * σ ^ 2) by ring,
      Real.sqrt_mul zero_le_two, mul_inv]; field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
  have hsq : (y - x₀) ^ 2 / 2 - 1 ≤ (y - x) ^ 2 := by
    have h1 : (x - x₀) ^ 2 ≤ 1 := by nlinarith [sq_abs (x - x₀), abs_nonneg (x - x₀)]
    nlinarith [sq_nonneg (y - x₀ - 2 * (x - x₀))]
  have hexp : Real.exp (-(y - x) ^ 2 / (2 * σ ^ 2)) ≤ Real.exp (1 / (2 * σ ^ 2)) *
        Real.exp (-(y - x₀) ^ 2 / (2 * (Real.sqrt 2 * σ) ^ 2)) := by
    rw [← Real.exp_add, mul_pow, Real.sq_sqrt zero_le_two]; refine Real.exp_le_exp.mpr ?_
    rw [show 1 / (2 * σ ^ 2) + -(y - x₀) ^ 2 / (2 * (2 * σ ^ 2)) =
      -((y - x₀) ^ 2 / 2 - 1) / (2 * σ ^ 2) by ring, neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_right hsq (by positivity)
  rw [hsqrt]; exact (mul_le_mul_of_nonneg_left hexp (by positivity)).trans_eq (by ring)

/-- Continuity of $x \mapsto \mathrm{condOutputKL}\ P_X\ \sigma\ x$ for any probability measure
$P_X$ with finite second moment (`MemLp id 2 P_X`) and $\sigma > 0$. -/
theorem continuous_condOutputKL (P_X : Measure ℝ) [IsProbabilityMeasure P_X]
    (hX : MemLp id 2 P_X) {σ : ℝ} (hσ : 0 < σ) : Continuous (condOutputKL P_X σ) := by
  rw [show condOutputKL P_X σ = fun x ↦ -(1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * σ ^ 2) -
      ∫ y, gaussianPDF σ (y - x) * Real.log (wiretapOutputPDF P_X σ y) from
    funext (condOutputKL_eq_neg_half_log_sub_integral P_X hX hσ)]
  refine continuous_const.sub (continuous_iff_continuousAt.mpr fun x₀ ↦ ?_)
  set C := (smoothedLogDomConst P_X (σ ^ 2) (σ ^ 2) + 1) *
    (Real.sqrt 2 * Real.exp (1 / (2 * σ ^ 2)))
  have hσ2 : 0 < Real.sqrt 2 * σ := by positivity
  refine continuousAt_of_dominated (bound := fun y ↦
      C * ((1 + y ^ 2) * gaussianPDF (Real.sqrt 2 * σ) (y - x₀)))
    (Eventually.of_forall fun x ↦
      (integrable_gaussianPDF_mul_log_wiretapOutputPDF P_X hX hσ x).aestronglyMeasurable)
    ?_ ((integrable_one_add_sq_mul_gaussianPDF_sub hσ2 x₀).const_mul C) ?_
  · filter_upwards [Metric.closedBall_mem_nhds x₀ zero_lt_one] with x hx
    refine ae_of_all _ fun y ↦ ?_
    rw [Metric.mem_closedBall, Real.dist_eq] at hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDF_nonneg _ _)]
    have hK : 0 ≤ Real.sqrt 2 * Real.exp (1 / (2 * σ ^ 2)) *
        gaussianPDF (Real.sqrt 2 * σ) (y - x₀) :=
      mul_nonneg (by positivity) (gaussianPDF_nonneg _ _)
    exact (mul_le_mul (gaussianPDF_sub_le_of_abs_sub_le_one hσ hx y)
      (abs_log_wiretapOutputPDF_le P_X hX hσ y) (abs_nonneg _) hK).trans_eq (by dsimp [C]; ring)
  · refine ae_of_all _ fun y ↦ Continuous.continuousAt ?_
    have hc : Continuous (fun x ↦ gaussianPDF σ (y - x)) := by
      simp only [gaussianPDF_def, gaussianPDFReal_def]; fun_prop
    exact hc.mul continuous_const

/-- Product integrability of $(x, y) \mapsto \phi_\sigma(y - x) \log f_{Y; P_X}(y)$ with respect
to $Q \otimes \mathrm{vol}$. -/
lemma integrable_prod_gaussianPDF_mul_log_wiretapOutputPDF (Q P_X : Measure ℝ)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P_X] (hQ : MemLp id 2 Q) (hP : MemLp id 2 P_X)
    {σ : ℝ} (hσ : 0 < σ) : Integrable (Function.uncurry fun x y ↦
      gaussianPDF σ (y - x) * Real.log (wiretapOutputPDF P_X σ y)) (Q.prod volume) := by
  have hv : (σ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ)).ne'
  set C := smoothedLogDomConst P_X (σ ^ 2) (σ ^ 2) + 1
  have hm : Measurable (Function.uncurry fun x y ↦
      gaussianPDF σ (y - x) * Real.log (wiretapOutputPDF P_X σ y)) := by
    have hm1 : Measurable (Function.uncurry fun x y : ℝ ↦ gaussianPDF σ (y - x)) := by
      simp only [gaussianPDF_def, gaussianPDFReal_def]; fun_prop
    have hm2 : Measurable (fun p : ℝ × ℝ ↦ Real.log (wiretapOutputPDF P_X σ p.2)) :=
      ((continuous_wiretapOutputPDF P_X hσ).log fun y ↦
        (wiretapOutputPDF_pos P_X hσ y).ne').measurable.comp measurable_snd
    exact hm1.mul hm2
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
    ⟨ae_of_all Q fun x ↦ integrable_gaussianPDF_mul_log_wiretapOutputPDF P_X hP hσ x, ?_⟩
  have hdom_x : Integrable (fun x : ℝ ↦ C * (1 + (x ^ 2 + σ ^ 2))) Q :=
    ((integrable_const (1 : ℝ)).add (hQ.integrable_sq.add (integrable_const (σ ^ 2)))).const_mul C
  refine hdom_x.mono' hm.norm.aestronglyMeasurable.integral_prod_right' (ae_of_all Q fun x ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
  refine (integral_mono (integrable_gaussianPDF_mul_log_wiretapOutputPDF P_X hP hσ x).norm
    ((integrable_one_add_sq_mul_gaussianPDF_sub hσ x).const_mul C) fun y ↦ ?_).trans_eq ?_
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussianPDF_nonneg _ _)]
    exact (mul_le_mul_of_nonneg_left (abs_log_wiretapOutputPDF_le P_X hP hσ y)
      (gaussianPDF_nonneg _ _)).trans_eq (by ring)
  · rw [integral_const_mul]; congr 1; have h_add := integrable_gaussianPDF_sub hσ x
    have h_sq : Integrable (fun y : ℝ ↦ y ^ 2 * gaussianPDF σ (y - x)) volume :=
      ((integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul hv).mp
        (memLp_id_gaussianReal (μ := x) (v := (σ ^ 2).toNNReal) 2).integrable_sq).congr
        (ae_of_all _ fun y ↦ by
          dsimp only [id_eq]; rw [gaussianPDFReal_eq_gaussianPDF_sub, smul_eq_mul, mul_comm])
    have h_sq_val : ∫ y, y ^ 2 * gaussianPDF σ (y - x) = x ^ 2 + σ ^ 2 := by
      have h_eq := integral_sq_gaussianReal x (σ ^ 2).toNNReal
      rw [integral_gaussianReal_eq_integral_smul hv, Real.coe_toNNReal _ (sq_nonneg σ),
        add_comm] at h_eq
      rw [← h_eq]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by
        dsimp only; rw [gaussianPDFReal_eq_gaussianPDF_sub, smul_eq_mul, mul_comm])
    rw [show (fun y : ℝ ↦ (1 + y ^ 2) * gaussianPDF σ (y - x)) =
        fun y ↦ gaussianPDF σ (y - x) + y ^ 2 * gaussianPDF σ (y - x) by ext y; ring,
      integral_add h_add h_sq, integral_gaussianPDF_sub_eq_one hσ x, h_sq_val]

/-- Fubini swap identity for $\int \int \phi_\sigma(y - x) \log f_{Y; P_X}(y)\,\mathrm{d}y\,
\mathrm{d}Q(x)$. -/
lemma integral_integral_gaussianPDF_mul_log_wiretapOutputPDF (Q P_X : Measure ℝ)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P_X] (hQ : MemLp id 2 Q) (hP : MemLp id 2 P_X)
    {σ : ℝ} (hσ : 0 < σ) :
    ∫ x, (∫ y, gaussianPDF σ (y - x) * Real.log (wiretapOutputPDF P_X σ y)) ∂Q =
      ∫ y, wiretapOutputPDF Q σ y * Real.log (wiretapOutputPDF P_X σ y) := by
  rw [integral_integral_swap (integrable_prod_gaussianPDF_mul_log_wiretapOutputPDF Q P_X hQ hP hσ)]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by
    dsimp only; rw [integral_mul_const, ← wiretapOutputPDF_eq_integral])

/-- For any probability measures $Q, P_X$ with finite second moments (`MemLp id 2 Q`, `MemLp id 2
P_X`) and $\sigma > 0$, `condOutputKL P_X σ` is $Q$-integrable. -/
theorem integrable_condOutputKL (Q P_X : Measure ℝ) [IsProbabilityMeasure Q]
    [IsProbabilityMeasure P_X] (hQ : MemLp id 2 Q) (hP : MemLp id 2 P_X) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (condOutputKL P_X σ) Q := by
  rw [show condOutputKL P_X σ = fun x ↦ -(1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * σ ^ 2) -
      ∫ y, gaussianPDF σ (y - x) * Real.log (wiretapOutputPDF P_X σ y) from
    funext (condOutputKL_eq_neg_half_log_sub_integral P_X hP hσ)]
  exact (integrable_const _).sub
    (integrable_prod_gaussianPDF_mul_log_wiretapOutputPDF Q P_X hQ hP hσ).integral_prod_left

/-- Scalar Gaussian channel mutual information $I(X; Y) = \int_{\mathbb{R}}
\mathsf{D}(f_{Y|X}(\cdot|x) \| f_Y)\,\mathrm{d}P_X(x)$. -/
@[expose] noncomputable def channelMutualInfoGaussian (P_X : Measure ℝ) (σ : ℝ) : ℝ :=
  ∫ x, condOutputKL P_X σ x ∂P_X

/-- Definitional unfolding of `channelMutualInfoGaussian`. -/
lemma channelMutualInfoGaussian_def (P_X : Measure ℝ) (σ : ℝ) :
    channelMutualInfoGaussian P_X σ = ∫ x, condOutputKL P_X σ x ∂P_X := rfl

/-- Differential-negentropy representation of scalar Gaussian channel mutual information under
finite second moment (`MemLp id 2 P_X`) and $\sigma > 0$. -/
theorem channelMutualInfoGaussian_eq_neg_negentropy_sub (P_X : Measure ℝ) [IsProbabilityMeasure P_X]
    (hX : MemLp id 2 P_X) {σ : ℝ} (hσ : 0 < σ) : channelMutualInfoGaussian P_X σ =
      -ProbabilityTheory.gaussianSmoothedNegentropy P_X (σ ^ 2) -
        (1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * σ ^ 2) := by
  have h_int : Integrable
      (fun x ↦ ∫ y, gaussianPDF σ (y - x) * Real.log (wiretapOutputPDF P_X σ y)) P_X :=
    (integrable_prod_gaussianPDF_mul_log_wiretapOutputPDF P_X P_X hX hX hσ).integral_prod_left
  rw [channelMutualInfoGaussian_def, show (fun x ↦ condOutputKL P_X σ x) = fun x ↦
      -(1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * σ ^ 2) -
        ∫ y, gaussianPDF σ (y - x) * Real.log (wiretapOutputPDF P_X σ y) from
      funext (condOutputKL_eq_neg_half_log_sub_integral P_X hX hσ),
    integral_sub (integrable_const _) h_int, integral_const, probReal_univ, one_smul,
    integral_integral_gaussianPDF_mul_log_wiretapOutputPDF P_X P_X hX hX hσ]
  simp_rw [wiretapOutputPDF_def, ← gaussianSmoothedNegentropy_def]; ring

/-- Differential-negentropy representation of scalar Gaussian channel mutual information for an
amplitude-constrained input distribution $P_X$ and $\sigma > 0$. -/
theorem IsAmplitudeConstrained.channelMutualInfoGaussian_eq {P_X : Measure ℝ} {A σ : ℝ}
    (hP : IsAmplitudeConstrained P_X A) (hσ : 0 < σ) : channelMutualInfoGaussian P_X σ =
      -ProbabilityTheory.gaussianSmoothedNegentropy P_X (σ ^ 2) -
        (1 / 2) * Real.log (2 * Real.pi * Real.exp 1 * σ ^ 2) := by
  have := hP.1; exact channelMutualInfoGaussian_eq_neg_negentropy_sub P_X hP.memLp_id_two hσ

/-- A deterministic (Dirac) input distribution has zero Gaussian channel mutual information. -/
@[simp, grind =] theorem channelMutualInfoGaussian_dirac (x₀ σ : ℝ) :
    channelMutualInfoGaussian (Measure.dirac x₀) σ = 0 := by
  rw [channelMutualInfoGaussian_def, integral_dirac, condOutputKL_dirac_self]

/-- Wiretap secrecy rate $R_s(P_X) = I(X; Y_1) - I(X; Y_2)$ across a Gaussian wiretap channel. -/
@[expose] noncomputable def secrecyRate (P_X : Measure ℝ) (σ₁ σ₂ : ℝ) : ℝ :=
  channelMutualInfoGaussian P_X σ₁ - channelMutualInfoGaussian P_X σ₂

/-- Definitional unfolding of `secrecyRate`. -/
lemma secrecyRate_def (P_X : Measure ℝ) (σ₁ σ₂ : ℝ) : secrecyRate P_X σ₁ σ₂ =
      channelMutualInfoGaussian P_X σ₁ - channelMutualInfoGaussian P_X σ₂ := rfl

/-- Differential-negentropy formula for `secrecyRate` under finite second moment (`MemLp id 2 P_X`)
and $\sigma_1, \sigma_2 > 0$. -/
theorem secrecyRate_eq_negentropy_sub_add_log (P_X : Measure ℝ) [IsProbabilityMeasure P_X]
    (hX : MemLp id 2 P_X) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) : secrecyRate P_X σ₁ σ₂ =
      ProbabilityTheory.gaussianSmoothedNegentropy P_X (σ₂ ^ 2) -
        ProbabilityTheory.gaussianSmoothedNegentropy P_X (σ₁ ^ 2) + Real.log (σ₂ / σ₁) := by
  have h2πe : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  rw [secrecyRate_def, channelMutualInfoGaussian_eq_neg_negentropy_sub P_X hX hσ₁,
    channelMutualInfoGaussian_eq_neg_negentropy_sub P_X hX hσ₂,
    Real.log_mul h2πe.ne' (sq_pos_of_pos hσ₁).ne', Real.log_mul h2πe.ne' (sq_pos_of_pos hσ₂).ne',
    Real.log_pow, Real.log_pow, Real.log_div hσ₂.ne' hσ₁.ne']; push_cast; ring

/-- A deterministic (Dirac) input distribution achieves zero wiretap secrecy rate. -/
@[simp, grind =] theorem secrecyRate_dirac (x₀ σ₁ σ₂ : ℝ) :
    secrecyRate (Measure.dirac x₀) σ₁ σ₂ = 0 := by simp [secrecyRate_def]

/-- Secrecy capacity $C_s(\sigma_1, \sigma_2, A) = \sup_{P_X : |X| \le A} (I(X; Y_1) - I(X; Y_2))$
of the amplitude-constrained scalar Gaussian wiretap channel (eq. `\label{eq:Secracy_CAP}`). -/
@[expose] noncomputable def secrecyCapacity (σ₁ σ₂ A : ℝ) : ℝ :=
  sSup ((fun P_X ↦ secrecyRate P_X σ₁ σ₂) '' {P_X : Measure ℝ | IsAmplitudeConstrained P_X A})

/-- Definitional unfolding of `secrecyCapacity`. -/
lemma secrecyCapacity_def (σ₁ σ₂ A : ℝ) : secrecyCapacity σ₁ σ₂ A =
      sSup ((fun P_X ↦ secrecyRate P_X σ₁ σ₂) ''
        {P_X : Measure ℝ | IsAmplitudeConstrained P_X A}) := rfl

/-- An input distribution $P_X$ is secrecy-capacity-achieving for $(\sigma_1, \sigma_2, A)$ if $P_X$
satisfies $|X| \le A$ and maximizes `secrecyRate` among all amplitude-constrained inputs. -/
@[expose] def IsSecrecyCapacityAchieving (P_X : Measure ℝ) (σ₁ σ₂ A : ℝ) : Prop :=
  IsAmplitudeConstrained P_X A ∧
    ∀ Q : Measure ℝ, IsAmplitudeConstrained Q A → secrecyRate Q σ₁ σ₂ ≤ secrecyRate P_X σ₁ σ₂

/-- Definitional unfolding of `IsSecrecyCapacityAchieving`. -/
lemma isSecrecyCapacityAchieving_def (P_X : Measure ℝ) (σ₁ σ₂ A : ℝ) :
    IsSecrecyCapacityAchieving P_X σ₁ σ₂ A = (IsAmplitudeConstrained P_X A ∧
        ∀ Q : Measure ℝ, IsAmplitudeConstrained Q A →
          secrecyRate Q σ₁ σ₂ ≤ secrecyRate P_X σ₁ σ₂) := rfl

/-- Characterization of `IsSecrecyCapacityAchieving`. -/
@[simp, grind =] lemma isSecrecyCapacityAchieving_iff (P_X : Measure ℝ) (σ₁ σ₂ A : ℝ) :
    IsSecrecyCapacityAchieving P_X σ₁ σ₂ A ↔ IsAmplitudeConstrained P_X A ∧
        ∀ Q : Measure ℝ, IsAmplitudeConstrained Q A →
          secrecyRate Q σ₁ σ₂ ≤ secrecyRate P_X σ₁ σ₂ := Iff.rfl

/-- Any secrecy-capacity-achieving distribution $P_X$ attains `secrecyCapacity σ₁ σ₂ A`. -/
theorem IsSecrecyCapacityAchieving.secrecyRate_eq_secrecyCapacity {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (h : IsSecrecyCapacityAchieving P_X σ₁ σ₂ A) :
    secrecyRate P_X σ₁ σ₂ = secrecyCapacity σ₁ σ₂ A := by
  symm; refine IsGreatest.csSup_eq ⟨⟨P_X, h.1, rfl⟩, ?_⟩; rintro _ ⟨Q, hQ, rfl⟩; exact h.2 Q hQ

/-- When a secrecy-capacity-achieving distribution exists, the secrecy capacity is nonnegative. -/
theorem IsSecrecyCapacityAchieving.secrecyCapacity_nonneg {P_X : Measure ℝ} {σ₁ σ₂ A : ℝ}
    (h : IsSecrecyCapacityAchieving P_X σ₁ σ₂ A) : 0 ≤ secrecyCapacity σ₁ σ₂ A := by
  rw [← h.secrecyRate_eq_secrecyCapacity, ← secrecyRate_dirac 0 σ₁ σ₂]
  exact h.2 (Measure.dirac 0) (isAmplitudeConstrained_dirac_zero h.1.nonneg)

end ChannelDensitiesAndCapacity

/-! ### 3. Canonical Information-Theoretic Bridge (Eqs. (1)–(4)) -/

section CanonicalInformationTheoryBridge

open InformationTheory

/-- Scalar Gaussian channel Markov kernel $x \mapsto \mathcal{N}(x, \sigma^2)$ defined as the
1-coordinate specialization of `InformationTheory.awgnKernel`. -/
@[expose] noncomputable def scalarGaussianKernel (σ : ℝ) : Kernel ℝ ℝ :=
  ((awgnKernel Unit (σ ^ 2).toNNReal).map (MeasurableEquiv.funUnique Unit ℝ)).comap
    (MeasurableEquiv.funUnique Unit ℝ).symm
    (MeasurableEquiv.funUnique Unit ℝ).symm.measurable

/-- Definitional unfolding of `scalarGaussianKernel`. -/
lemma scalarGaussianKernel_def (σ : ℝ) :
    scalarGaussianKernel σ =
      ((awgnKernel Unit (σ ^ 2).toNNReal).map (MeasurableEquiv.funUnique Unit ℝ)).comap
        (MeasurableEquiv.funUnique Unit ℝ).symm
        (MeasurableEquiv.funUnique Unit ℝ).symm.measurable := rfl

/-- Evaluation of `scalarGaussianKernel` on $x \in \mathbb{R}$ gives
`gaussianReal x (σ ^ 2).toNNReal`. -/
@[simp] theorem scalarGaussianKernel_apply (σ x : ℝ) :
    scalarGaussianKernel σ x = gaussianReal x (σ ^ 2).toNNReal := by
  rw [scalarGaussianKernel_def, Kernel.comap_apply,
    Kernel.map_apply _ (MeasurableEquiv.funUnique Unit ℝ).measurable]
  change (Measure.pi fun _ : Unit ↦ gaussianReal x (σ ^ 2).toNNReal).map (Function.eval ()) =
    gaussianReal x (σ ^ 2).toNNReal
  exact (MeasureTheory.measurePreserving_eval
    (fun _ : Unit ↦ gaussianReal x (σ ^ 2).toNNReal) ()).map_eq

instance isMarkovKernel_scalarGaussianKernel (σ : ℝ) :
    IsMarkovKernel (scalarGaussianKernel σ) :=
  ⟨fun x ↦ by rw [scalarGaussianKernel_apply]; infer_instance⟩

/-- Pushforward output law `scalarGaussianKernel σ ∘ₘ P_X` has Lebesgue density
`wiretapOutputPDF P_X σ`. -/
theorem comp_scalarGaussianKernel_eq_withDensity (P_X : Measure ℝ) [IsProbabilityMeasure P_X]
    {σ : ℝ} (hσ : 0 < σ) :
    scalarGaussianKernel σ ∘ₘ P_X =
      volume.withDensity (fun y ↦ ENNReal.ofReal (wiretapOutputPDF P_X σ y)) := by
  have hv : (σ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ)).ne'
  have hpdf_meas : Measurable (Function.uncurry fun x y : ℝ ↦
      ENNReal.ofReal (gaussianPDF σ (y - x))) := by
    refine ENNReal.measurable_ofReal.comp ?_
    simp only [gaussianPDF_def, gaussianPDFReal_def]; fun_prop
  ext s hs
  rw [Measure.bind_apply hs (scalarGaussianKernel σ).aemeasurable,
    withDensity_apply _ hs]
  have hrow : ∀ x : ℝ, scalarGaussianKernel σ x s =
      ∫⁻ y in s, ENNReal.ofReal (gaussianPDF σ (y - x)) := fun x ↦ by
    rw [scalarGaussianKernel_apply, gaussianReal_of_var_ne_zero x hv, withDensity_apply _ hs]
    refine lintegral_congr fun y ↦ ?_
    rw [ProbabilityTheory.gaussianPDF_def]
    dsimp only
    rw [gaussianPDFReal_eq_gaussianPDF_sub]
  simp_rw [hrow]
  have hswap : ∫⁻ x, (∫⁻ y in s, ENNReal.ofReal (gaussianPDF σ (y - x))) ∂P_X =
      ∫⁻ y in s, (∫⁻ x, ENNReal.ofReal (gaussianPDF σ (y - x)) ∂P_X) := by
    exact (lintegral_lintegral_swap (μ := P_X) (ν := volume.restrict s)
      hpdf_meas.aemeasurable)
  rw [hswap]
  refine setLIntegral_congr_fun hs fun y _ ↦ ?_
  have hint : Integrable (fun x ↦ gaussianPDF σ (y - x)) P_X := by
    have heq : (fun x ↦ gaussianPDF σ (y - x)) =
        fun x ↦ ProbabilityTheory.gaussianPDFReal x (σ ^ 2).toNNReal y :=
      funext fun x ↦ (gaussianPDFReal_eq_gaussianPDF_sub x σ y).symm
    rw [heq]; exact ProbabilityTheory.integrable_gaussianPDFReal_left P_X (sq_pos_of_pos hσ) y
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all P_X fun x ↦ gaussianPDF_nonneg σ (y - x)), wiretapOutputPDF_eq_integral]

/-- General relative entropy evaluation between two probability measures on $\mathbb{R}$ with
strictly positive integrable densities `p, q : ℝ → ℝ`. -/
lemma toReal_klDiv_withDensity_of_pos {p q : ℝ → ℝ}
    (hp_meas : Measurable p) (hq_meas : Measurable q)
    (hp_pos : ∀ y, 0 < p y) (hq_pos : ∀ y, 0 < q y)
    (hp_int : Integrable p volume) (hq_int : Integrable q volume)
    (hp1 : ∫ y, p y = 1) (hq1 : ∫ y, q y = 1)
    (h_llr : Integrable (fun y ↦ p y * Real.log (p y / q y)) volume) :
    let μ := volume.withDensity (fun y ↦ ENNReal.ofReal (p y))
    let ν := volume.withDensity (fun y ↦ ENNReal.ofReal (q y))
    μ ≪ ν ∧ Integrable (llr μ ν) μ ∧
      (klDiv μ ν).toReal = ∫ y, p y * Real.log (p y / q y) := by
  intro μ ν
  have hm_p : Measurable (fun y ↦ ENNReal.ofReal (p y)) := ENNReal.measurable_ofReal.comp hp_meas
  have hm_q : Measurable (fun y ↦ ENNReal.ofReal (q y)) := ENNReal.measurable_ofReal.comp hq_meas
  have hμ_univ : μ Set.univ = 1 := by
    dsimp [μ]; rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hp_int (ae_of_all _ fun y ↦ (hp_pos y).le),
      hp1, ENNReal.ofReal_one]
  have hν_univ : ν Set.univ = 1 := by
    dsimp [ν]; rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hq_int (ae_of_all _ fun y ↦ (hq_pos y).le),
      hq1, ENNReal.ofReal_one]
  have : IsProbabilityMeasure μ := ⟨hμ_univ⟩
  have : IsProbabilityMeasure ν := ⟨hν_univ⟩
  have hμ_vol : μ ≪ volume := withDensity_absolutelyContinuous _ _
  have hvol_ν : volume ≪ ν := withDensity_absolutelyContinuous' hm_q.aemeasurable
    (ae_of_all _ fun y ↦ (ENNReal.ofReal_pos.mpr (hq_pos y)).ne')
  have hμν : μ ≪ ν := hμ_vol.trans hvol_ν
  have h1 := Measure.rnDeriv_withDensity_right μ volume hm_q.aemeasurable
    (ae_of_all _ fun y ↦ (ENNReal.ofReal_pos.mpr (hq_pos y)).ne')
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_ne_top)
  have h2 := Measure.rnDeriv_withDensity volume hm_p
  have h_llr_vol : llr μ ν =ᵐ[volume] fun y ↦ Real.log (p y / q y) := by
    filter_upwards [h1, h2] with y hy1 hy2
    dsimp [llr, μ, ν] at hy1 hy2 ⊢
    rw [hy1, hy2, mul_comm, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos (hq_pos y),
      ENNReal.toReal_ofReal (div_pos (hp_pos y) (hq_pos y)).le]
  have h_llr_μ : llr μ ν =ᵐ[μ] fun y ↦ Real.log (p y / q y) := hμ_vol.ae_eq h_llr_vol
  have h_int_log : Integrable (fun y ↦ Real.log (p y / q y)) μ :=
    (integrable_withDensity_iff hm_p (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mpr
      (h_llr.congr (ae_of_all _ fun y ↦ by
        dsimp only; rw [ENNReal.toReal_ofReal (hp_pos y).le, mul_comm]))
  have h_int_llr : Integrable (llr μ ν) μ := h_int_log.congr h_llr_μ.symm
  refine ⟨hμν, h_int_llr, ?_⟩
  rw [toReal_klDiv_of_measure_eq hμν (by rw [hμ_univ, hν_univ]), integral_congr_ae h_llr_μ,
    integral_withDensity_eq_integral_toReal_smul hm_p (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by
    dsimp only; rw [ENNReal.toReal_ofReal (hp_pos y).le, smul_eq_mul])

/-- Pointwise Kullback–Leibler divergence between `scalarGaussianKernel σ x` and the marginal
output law `scalarGaussianKernel σ ∘ₘ P_X` is finite and equals `condOutputKL P_X σ x`. -/
theorem toReal_klDiv_scalarGaussianKernel_eq_condOutputKL (P_X : Measure ℝ)
    [IsProbabilityMeasure P_X] (hX : MemLp id 2 P_X) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    klDiv (scalarGaussianKernel σ x) (scalarGaussianKernel σ ∘ₘ P_X) ≠ ∞ ∧
      (klDiv (scalarGaussianKernel σ x) (scalarGaussianKernel σ ∘ₘ P_X)).toReal =
        condOutputKL P_X σ x := by
  have hv : (σ ^ 2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hσ)).ne'
  let p : ℝ → ℝ := fun y ↦ gaussianPDF σ (y - x)
  let q : ℝ → ℝ := wiretapOutputPDF P_X σ
  have hp_meas : Measurable p := by simp only [p, gaussianPDF_def, gaussianPDFReal_def]; fun_prop
  have hq_meas : Measurable q := (continuous_wiretapOutputPDF P_X hσ).measurable
  have h_llr : Integrable (fun y ↦ p y * Real.log (p y / q y)) volume := by
    refine ((integrable_gaussianPDF_mul_log_gaussianPDF hσ x).sub
      (integrable_gaussianPDF_mul_log_wiretapOutputPDF P_X hX hσ x)).congr
      (ae_of_all _ fun y ↦ ?_)
    dsimp only [Pi.sub_apply, p, q]
    rw [Real.log_div (gaussianPDF_pos hσ _).ne' (wiretapOutputPDF_pos P_X hσ y).ne', mul_sub]
  have hkl := toReal_klDiv_withDensity_of_pos hp_meas hq_meas
    (fun y ↦ gaussianPDF_pos hσ (y - x)) (wiretapOutputPDF_pos P_X hσ)
    (integrable_gaussianPDF_sub hσ x) (integrable_wiretapOutputPDF P_X hσ)
    (integral_gaussianPDF_sub_eq_one hσ x) (integral_wiretapOutputPDF_eq_one P_X hσ) h_llr
  have h_src : scalarGaussianKernel σ x = volume.withDensity (fun y ↦ ENNReal.ofReal (p y)) := by
    rw [scalarGaussianKernel_apply, gaussianReal_of_var_ne_zero x hv]
    congr 1 with y
    rw [ProbabilityTheory.gaussianPDF_def]
    dsimp only
    rw [gaussianPDFReal_eq_gaussianPDF_sub]
  have h_tgt : scalarGaussianKernel σ ∘ₘ P_X =
      volume.withDensity (fun y ↦ ENNReal.ofReal (q y)) :=
    comp_scalarGaussianKernel_eq_withDensity P_X hσ
  rw [h_src, h_tgt]
  exact ⟨klDiv_ne_top hkl.1 hkl.2.1, hkl.2.2⟩

private lemma channelMutualInfoGaussian_nonneg_of_memLp (P_X : Measure ℝ)
    [IsProbabilityMeasure P_X] (hX : MemLp id 2 P_X) {σ : ℝ} (hσ : 0 < σ) :
    0 ≤ channelMutualInfoGaussian P_X σ := by
  rw [channelMutualInfoGaussian_def]
  exact integral_nonneg fun x ↦ by
    rw [← (toReal_klDiv_scalarGaussianKernel_eq_condOutputKL P_X hX hσ x).2]
    exact ENNReal.toReal_nonneg

/-- Equivalence between canonical `InformationTheory.channelMutualInfo` of `scalarGaussianKernel σ`
and `ENNReal.ofReal (channelMutualInfoGaussian P_X σ)`. -/
theorem channelMutualInfo_scalarGaussianKernel_eq_ofReal (P_X : Measure ℝ)
    [IsProbabilityMeasure P_X] (hX : MemLp id 2 P_X) {σ : ℝ} (hσ : 0 < σ) :
    channelMutualInfo P_X (scalarGaussianKernel σ) =
      ENNReal.ofReal (channelMutualInfoGaussian P_X σ) := by
  have h_pt : ∀ x, klDiv (scalarGaussianKernel σ x) (scalarGaussianKernel σ ∘ₘ P_X) =
      ENNReal.ofReal (condOutputKL P_X σ x) := fun x ↦ by
    have hkl := toReal_klDiv_scalarGaussianKernel_eq_condOutputKL P_X hX hσ x
    rw [← hkl.2, ENNReal.ofReal_toReal hkl.1]
  rw [channelMutualInfo_eq_lintegral_klDiv, lintegral_congr h_pt, channelMutualInfoGaussian_def,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_condOutputKL P_X P_X hX hX hσ)
      (ae_of_all P_X fun x ↦ by
        rw [← (toReal_klDiv_scalarGaussianKernel_eq_condOutputKL P_X hX hσ x).2]
        exact ENNReal.toReal_nonneg)]

/-- Joint law identification `(X, X + N)_\# P = (P.map X) ⊗ₘ scalarGaussianKernel σ` for
independent $X$ and $N \sim \mathcal{N}(0, \sigma^2)$. -/
theorem map_add_eq_compProd_scalarGaussianKernel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X N : Ω → ℝ}
    (hX : AEMeasurable X P) (hN : AEMeasurable N P) (hind : X ⟂ᵢ[P] N) {σ : ℝ}
    (hlaw : P.map N = gaussianReal 0 (σ ^ 2).toNNReal) :
    P.map (fun ω ↦ (X ω, X ω + N ω)) = (P.map X) ⊗ₘ scalarGaussianKernel σ := by
  have hm_prod : AEMeasurable (fun ω ↦ (X ω, N ω)) P := hX.prodMk hN
  have h_pair : P.map (fun ω ↦ (X ω, N ω)) =
      (P.map X).prod (gaussianReal 0 (σ ^ 2).toNNReal) := by
    rw [← hlaw]; exact (indepFun_iff_map_prod_eq_prod_map_map hX hN).1 hind
  have hψ : Measurable (fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2)) :=
    measurable_fst.prodMk (measurable_fst.add measurable_snd)
  have h_comp : P.map (fun ω ↦ (X ω, X ω + N ω)) =
      (P.map (fun ω ↦ (X ω, N ω))).map (fun p : ℝ × ℝ ↦ (p.1, p.1 + p.2)) := by
    rw [AEMeasurable.map_map_of_aemeasurable hψ.aemeasurable hm_prod]; rfl
  rw [h_comp, h_pair]
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  ext s hs
  rw [Measure.map_apply hψ hs, Measure.prod_apply (hψ hs), Measure.compProd_apply hs]
  refine lintegral_congr fun x ↦ ?_
  have hmap : gaussianReal x (σ ^ 2).toNNReal =
      (gaussianReal 0 (σ ^ 2).toNNReal).map (fun t ↦ x + t) := by
    rw [gaussianReal_map_const_add, zero_add]
  rw [scalarGaussianKernel_apply, hmap,
    Measure.map_apply (measurable_const_add x) (measurable_prodMk_left hs)]
  rfl

/-- Canonical equality `I_P(X; Y_1 | Y_2) = R_s(P_X)` for any mutually independent degraded
Gaussian wiretap coupling $Y_1 = X + N_1$, $Y_2 = Y_1 + \tilde{N}$ with $N_1 \sim \mathcal{N}(0,
\sigma_1^2)$ and $\tilde{N} \sim \mathcal{N}(0, \sigma_2^2 - \sigma_1^2)$ ($0 < \sigma_1 <
\sigma_2$, eqs. (1)–(4)). -/
theorem wiretap_degraded_secrecyRate_eq_toReal_condMutualInfoRV {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X N₁ N_tilde : Ω → ℝ}
    (hX : Measurable X) (hN₁ : Measurable N₁) (hN_tilde : Measurable N_tilde)
    (hind : iIndepFun ![X, N₁, N_tilde] P) {σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₁₂ : σ₁ < σ₂)
    (hX_mem : MemLp X 2 P) (hN₁_law : P.map N₁ = gaussianReal 0 (σ₁ ^ 2).toNNReal)
    (hNt_law : P.map N_tilde = gaussianReal 0 (σ₂ ^ 2 - σ₁ ^ 2).toNNReal) :
    let Y₁ : Ω → ℝ := fun ω ↦ X ω + N₁ ω
    let Y₂ : Ω → ℝ := fun ω ↦ Y₁ ω + N_tilde ω
    mutualInfoRV X Y₁ P = ENNReal.ofReal (channelMutualInfoGaussian (P.map X) σ₁) ∧
      mutualInfoRV X Y₂ P = ENNReal.ofReal (channelMutualInfoGaussian (P.map X) σ₂) ∧
      (condMutualInfoRV X Y₁ Y₂ P).toReal = secrecyRate (P.map X) σ₁ σ₂ := by
  intro Y₁ Y₂
  have hσ₂ : 0 < σ₂ := hσ₁.trans hσ₁₂
  have hdiff : 0 < σ₂ ^ 2 - σ₁ ^ 2 := sq_sub_sq_pos hσ₁ hσ₁₂
  have hind_X_N₁ : X ⟂ᵢ[P] N₁ := hind.indepFun (show (0 : Fin 3) ≠ 1 by decide)
  have hind_N₁_Nt : N₁ ⟂ᵢ[P] N_tilde := hind.indepFun (show (1 : Fin 3) ≠ 2 by decide)
  have hm_vec : ∀ i : Fin 3, Measurable (![X, N₁, N_tilde] i) := by
    intro i; fin_cases i <;> assumption
  have hind_Nt_XN₁ : N_tilde ⟂ᵢ[P] fun ω ↦ (X ω, N₁ ω) :=
    (hind.indepFun_prodMk hm_vec 0 1 2 (by decide) (by decide)).symm
  have hind_X_N₁Nt : X ⟂ᵢ[P] fun ω ↦ (N₁ ω, N_tilde ω) :=
    (hind.indepFun_prodMk hm_vec 1 2 0 (by decide) (by decide)).symm
  have hind_X_N₂ : X ⟂ᵢ[P] fun ω ↦ N₁ ω + N_tilde ω :=
    hind_X_N₁Nt.comp measurable_id (measurable_fst.add measurable_snd)
  have hN₂_law : P.map (fun ω ↦ N₁ ω + N_tilde ω) = gaussianReal 0 (σ₂ ^ 2).toNNReal := by
    have hadd := gaussianReal_add_gaussianReal_of_indepFun hind_N₁_Nt
      ⟨hN₁.aemeasurable, hN₁_law⟩ ⟨hN_tilde.aemeasurable, hNt_law⟩
    have hv_eq : (σ₁ ^ 2).toNNReal + (σ₂ ^ 2 - σ₁ ^ 2).toNNReal = (σ₂ ^ 2).toNNReal := by
      ext; rw [NNReal.coe_add, Real.coe_toNNReal _ (sq_nonneg σ₁),
        Real.coe_toNNReal _ hdiff.le, Real.coe_toNNReal _ (sq_nonneg σ₂)]; ring
    have hadd_eq : Measure.map (fun ω ↦ N₁ ω + N_tilde ω) P = Measure.map (N₁ + N_tilde) P := rfl
    rw [hadd_eq, hadd, zero_add, hv_eq]
  have : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr inferInstance
  have hX_map : MemLp id 2 (P.map X) :=
    (memLp_map_measure_iff aestronglyMeasurable_id hX.aemeasurable).mpr hX_mem
  have hMI₁ : mutualInfoRV X Y₁ P = ENNReal.ofReal (channelMutualInfoGaussian (P.map X) σ₁) := by
    rw [mutualInfoRV_def, show (fun ω ↦ (X ω, Y₁ ω)) = fun ω ↦ (X ω, X ω + N₁ ω) from rfl,
      map_add_eq_compProd_scalarGaussianKernel hX.aemeasurable hN₁.aemeasurable hind_X_N₁ hN₁_law,
      ← channelMutualInfo_def,
      channelMutualInfo_scalarGaussianKernel_eq_ofReal (P.map X) hX_map hσ₁]
  have hMI₂ : mutualInfoRV X Y₂ P = ENNReal.ofReal (channelMutualInfoGaussian (P.map X) σ₂) := by
    have hY₂_eq : (fun ω ↦ (X ω, Y₂ ω)) = fun ω ↦ (X ω, X ω + (N₁ ω + N_tilde ω)) :=
      funext fun ω ↦ Prod.ext rfl (add_assoc (X ω) (N₁ ω) (N_tilde ω))
    have hN_sum_meas : AEMeasurable (fun ω ↦ N₁ ω + N_tilde ω) P := (hN₁.add hN_tilde).aemeasurable
    rw [mutualInfoRV_def, hY₂_eq,
      map_add_eq_compProd_scalarGaussianKernel hX.aemeasurable hN_sum_meas hind_X_N₂ hN₂_law,
      ← channelMutualInfo_def,
      channelMutualInfo_scalarGaussianKernel_eq_ofReal (P.map X) hX_map hσ₂]
  have hY₁_meas : Measurable Y₁ := hX.add hN₁
  have hY₂_meas : Measurable Y₂ := hY₁_meas.add hN_tilde
  have hind_Nt_XY₁ : N_tilde ⟂ᵢ[P] fun ω ↦ (X ω, Y₁ ω) :=
    hind_Nt_XN₁.comp measurable_id (measurable_fst.prodMk (measurable_fst.add measurable_snd))
  have hCMI_zero : condMutualInfoRV X Y₂ Y₁ P = 0 :=
    condMutualInfoRV_eq_zero_of_indepFun_of_comp hX.aemeasurable hY₁_meas.aemeasurable
      hN_tilde.aemeasurable (measurable_fst.add measurable_snd) hind_Nt_XY₁
  have hchain₁ := mutualInfoRV_prod_right_eq_add (P := P) hX.aemeasurable hY₁_meas.aemeasurable
    hY₂_meas.aemeasurable
  have hchain₂ := mutualInfoRV_prod_right_eq_add (P := P) hX.aemeasurable hY₂_meas.aemeasurable
    hY₁_meas.aemeasurable
  have hswap : mutualInfoRV X (fun ω ↦ (Y₁ ω, Y₂ ω)) P =
      mutualInfoRV X (fun ω ↦ (Y₂ ω, Y₁ ω)) P := by
    rw [mutualInfoRV_def, mutualInfoRV_def,
      show (P.map fun ω ↦ (X ω, (Y₂ ω, Y₁ ω))) =
        (P.map fun ω ↦ (X ω, (Y₁ ω, Y₂ ω))).map (Prod.map id Prod.swap) by
        rw [AEMeasurable.map_map_of_aemeasurable
          (measurable_id.prodMap measurable_swap).aemeasurable
          (hX.aemeasurable.prodMk (hY₁_meas.aemeasurable.prodMk hY₂_meas.aemeasurable))]
        rfl]
    have h1_le := mutualInfo_map_prodMap_le
      (P.map fun ω ↦ (X ω, (Y₁ ω, Y₂ ω))) measurable_id measurable_swap
    have hcomp_id : (Prod.map id Prod.swap ∘ Prod.map id Prod.swap :
        ℝ × (ℝ × ℝ) → ℝ × (ℝ × ℝ)) = id := by
      ext ⟨x, y, z⟩ <;> rfl
    have hback : ((P.map fun ω ↦ (X ω, (Y₁ ω, Y₂ ω))).map
        (Prod.map id Prod.swap)).map (Prod.map id Prod.swap) =
        P.map fun ω ↦ (X ω, (Y₁ ω, Y₂ ω)) := by
      rw [Measure.map_map (measurable_id.prodMap measurable_swap)
        (measurable_id.prodMap measurable_swap), hcomp_id, Measure.map_id]
    have h2_le : mutualInfo (P.map fun ω ↦ (X ω, (Y₁ ω, Y₂ ω))) ≤
        mutualInfo ((P.map fun ω ↦ (X ω, (Y₁ ω, Y₂ ω))).map (Prod.map id Prod.swap)) := by
      conv_lhs => rw [← hback]
      exact mutualInfo_map_prodMap_le _ measurable_id measurable_swap
    exact le_antisymm h2_le h1_le
  have hsum : mutualInfoRV X Y₂ P + condMutualInfoRV X Y₁ Y₂ P = mutualInfoRV X Y₁ P := by
    rw [← hchain₁, hswap, hchain₂, hCMI_zero, add_zero]
  have hCMI_ne_top : condMutualInfoRV X Y₁ Y₂ P ≠ ∞ := by
    intro htop
    rw [htop, add_top, hMI₁] at hsum
    exact ENNReal.ofReal_ne_top hsum.symm
  have hsum_real := congrArg ENNReal.toReal hsum
  have h_nn₁ := channelMutualInfoGaussian_nonneg_of_memLp (P.map X) hX_map hσ₁
  have h_nn₂ := channelMutualInfoGaussian_nonneg_of_memLp (P.map X) hX_map hσ₂
  rw [ENNReal.toReal_add (by rw [hMI₂]; exact ENNReal.ofReal_ne_top) hCMI_ne_top,
    hMI₁, hMI₂, ENNReal.toReal_ofReal h_nn₁, ENNReal.toReal_ofReal h_nn₂] at hsum_real
  refine ⟨hMI₁, hMI₂, ?_⟩
  rw [secrecyRate_def]; linarith

end CanonicalInformationTheoryBridge

end Papers.arxiv_2109_01566
