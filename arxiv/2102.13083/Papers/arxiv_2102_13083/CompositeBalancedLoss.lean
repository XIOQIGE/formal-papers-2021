module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Lahoucine Hobbad, Éric Marchand, and Idir Ouassou, "On shrinkage estimation of a spherically
symmetric distribution for balanced loss functions", arXiv:2102.13083,
https://arxiv.org/abs/2102.13083. Original paper copyright (c) 2021 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2102_13083.AdditiveBalancedLoss
public import Papers.arxiv_2102_13083.Defs
public import Papers.arxiv_2102_13083.Minimax
public import Papers.arxiv_2102_13083.ShrinkageMoments

import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import TauCeti.Probability.Density

/-!
# Dominance under Composite Balanced Loss and Simultaneous $L^{q/2}$ Dominance

This module formalizes Section 3 of Hobbad, Marchand, and Ouassou (`arXiv:2102.13083`), proving
Lemma 3.1 (``, repaired for $\delta_g = \delta_0 + (1 - \omega) g$), Theorem 3.1
(``), the ratio representation of the dominance cutoff (``),
its coincidences with Theorem 2.1 when $\ell = \rho = \mathrm{id}$ or $\omega = 0$, and
simultaneous Baranchik dominance across $L^{q/2}$ losses $\ell(t) = t^q$ for $q \in [q_0, 1]$
(``).

## Main declarations

- `Papers.arxiv_2102_13083.compositeBalancedLoss_sub_le`: Lemma 3.1 (``, repaired for
  $\delta_g = \delta_0 + (1 - \omega) g$).
- `Papers.arxiv_2102_13083.compositeTiltingNormConst`,
  `Papers.arxiv_2102_13083.compositeTiltedDensity`,
  `Papers.arxiv_2102_13083.isSphericalLocationDensity_compositeTiltedDensity`: tilted spherical
  model
  $f^*_Z(t) = \ell'((1 - \omega) t) f(t) / K_Z$.
- `Papers.arxiv_2102_13083.CompositeBalancedIntegrable`,
  `Papers.arxiv_2102_13083.baranchikEstimator_mem_compositeBalancedIntegrable`: measurable
  estimators with
  integrable composite balanced loss.
- `Papers.arxiv_2102_13083.compositeCutoff`, `Papers.arxiv_2102_13083.compositeCutoff_eq_ratio`,
  `Papers.arxiv_2102_13083.compositeCutoff_id_eq_additiveCutoff₁`,
  `Papers.arxiv_2102_13083.compositeCutoff_zero_weight_eq_additiveCutoff₁`: dominance cutoff
  (``) and Remark 3.1 identities at $\ell = \rho = \mathrm{id}$ and $\omega = 0$.
- `Papers.arxiv_2102_13083.dominatesUnder_compositeBalancedRisk_baranchik_id_of_lintegral`,
  `Papers.arxiv_2102_13083.dominatesUnder_compositeBalancedRisk_baranchik_id`,
  `Papers.arxiv_2102_13083.weaklyDominatesUnder_compositeBalancedRisk_baranchik_id`: Theorem 3.1
  (``).
- `Papers.arxiv_2102_13083.isCompositeLossFn_rpow`, `Papers.arxiv_2102_13083.compositeCutoffLq`,
  `Papers.arxiv_2102_13083.compositeCutoff_rpow_eq_compositeCutoffLq`,
  `Papers.arxiv_2102_13083.monotoneOn_compositeCutoffLq`,
  `Papers.arxiv_2102_13083.simultaneous_dominatesUnder_compositeBalancedRisk_rpow`: cutoff
  (``) and simultaneous dominance for $\ell(t) = t^q$, $q \in [q_0, 1]$.

## Source correspondence

- `manuscrit.tex`: Section 3.1 Lemma 3.1 (``),
  Theorem 3.1 (``), Remark 3.1, Section 3.2 (``,
  ``).

## Formalization notes

- Lemma 3.1 (``, line 393 of `manuscrit.tex`) writes $\Delta_{0,\ell}(\theta, \delta)$
  on the right-hand side instead of the unbalanced squared-error difference
  $\|\delta_0 + g - \theta\|^2 - \|\delta_0 - \theta\|^2$ for $\delta = \delta_0 + (1-\omega)g$
  (which line 420 then uses). Here `compositeBalancedLoss_sub_le` formalizes the valid inequality
  under `(1 - ω) * ‖δ₀ x - γ θ‖ ^ 2 > 0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal InnerProductSpace Topology

namespace Papers.arxiv_2102_13083

open ProbabilityTheory

/-! ### 1. Lemma 3.1 (``) -/

section Lemma3_1

variable {Θ E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Lemma 3.1 (``, repaired for $\delta_g = \delta_0 + (1 - \omega) g$)**: for
$\omega \in [0, 1)$, $\ell$ satisfying **C3** (`IsCompositeLossFn`), and
$\delta_0 x \ne \gamma \theta$,
$$L_{\omega,\ell}(\theta, \delta_0(x) + (1 - \omega) g(x)) - L_{\omega,\ell}(\theta, \delta_0(x))
\le (1 - \omega)^2 \ell'((1 - \omega)\|\delta_0(x) - \gamma(\theta)\|^2)
\bigl(\|\delta_0(x) + g(x) - \gamma(\theta)\|^2 - \|\delta_0(x) - \gamma(\theta)\|^2\bigr).$$ -/
theorem compositeBalancedLoss_sub_le {ω : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1) {ℓ : ℝ → ℝ}
    (hℓ : IsCompositeLossFn ℓ) (δ₀ g : E → E) (γ : Θ → E) (θ : Θ) (x : E)
    (hne : δ₀ x ≠ γ θ) :
    compositeBalancedLoss ω ℓ δ₀ γ θ x (δ₀ x + (1 - ω) • g x) -
        compositeBalancedLoss ω ℓ δ₀ γ θ x (δ₀ x) ≤
      (1 - ω) ^ 2 * deriv ℓ ((1 - ω) * ‖δ₀ x - γ θ‖ ^ 2) *
        (‖δ₀ x + g x - γ θ‖ ^ 2 - ‖δ₀ x - γ θ‖ ^ 2) := by
  have h1ω : 0 < 1 - ω := sub_pos.mpr hω.2
  have hpos : 0 < (1 - ω) * ‖δ₀ x - γ θ‖ ^ 2 :=
    mul_pos h1ω (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
  have harg : ω * ‖δ₀ x + (1 - ω) • g x - δ₀ x‖ ^ 2 +
        (1 - ω) * ‖δ₀ x + (1 - ω) • g x - γ θ‖ ^ 2 -
      (1 - ω) * ‖δ₀ x - γ θ‖ ^ 2 =
      (1 - ω) ^ 2 * (‖δ₀ x + g x - γ θ‖ ^ 2 - ‖δ₀ x - γ θ‖ ^ 2) := by
    have h1 : δ₀ x + (1 - ω) • g x - δ₀ x = (1 - ω) • g x := by abel
    have h2 : δ₀ x + (1 - ω) • g x - γ θ = (δ₀ x - γ θ) + (1 - ω) • g x := by abel
    have h3 : δ₀ x + g x - γ θ = (δ₀ x - γ θ) + g x := by abel
    rw [h1, h2, h3, norm_add_sq_real, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow,
      sq_abs, inner_smul_right]
    ring
  rw [compositeBalancedLoss_def, compositeBalancedLoss_target]
  have hconc := hℓ.sub_le_deriv_mul_sub
    (t₁ := ω * ‖δ₀ x + (1 - ω) • g x - δ₀ x‖ ^ 2 + (1 - ω) * ‖δ₀ x + (1 - ω) • g x - γ θ‖ ^ 2)
    (t₂ := (1 - ω) * ‖δ₀ x - γ θ‖ ^ 2)
    (add_nonneg (mul_nonneg hω.1 (sq_nonneg _)) (mul_nonneg h1ω.le (sq_nonneg _))) hpos
  rw [harg] at hconc
  linarith

/-- **Counterexample to the printed Lemma 3.1 (``, line 393 of `manuscrit.tex`)**:
for $\omega = 1/2$, $\ell(t) = t$, $\delta_0(x) = x$, $\gamma(\theta) = 0$, $g(x) = x$, and
$x \ne 0$, the printed right-hand side
$(1 - \omega)^2 \ell'((1 - \omega)\|\delta_0 x - \gamma \theta\|^2)
(\ell(\|\delta_0 x + (1 - \omega) g x - \gamma \theta\|^2) -
\ell(\|\delta_0 x - \gamma \theta\|^2))$
equals $\frac{5}{16}\|x\|^2$, which is strictly smaller than the left-hand side
$\frac{3}{4}\|x\|^2$. -/
theorem not_compositeBalancedLoss_sub_le_printed {x : E} (hx : x ≠ 0) :
    ¬ (compositeBalancedLoss (1 / 2 : ℝ) id id id (0 : E) x (x + (1 / 2 : ℝ) • x) -
        compositeBalancedLoss (1 / 2 : ℝ) id id id (0 : E) x x ≤
      (1 / 2 : ℝ) ^ 2 * deriv id ((1 / 2 : ℝ) * ‖x - (0 : E)‖ ^ 2) *
        (id (‖x + (1 / 2 : ℝ) • x - (0 : E)‖ ^ 2) - id (‖x - (0 : E)‖ ^ 2))) := by
  have hpos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
  have h1 : x + (1 / 2 : ℝ) • x - x = (1 / 2 : ℝ) • x := by abel
  have h2 : x + (1 / 2 : ℝ) • x - (0 : E) = (3 / 2 : ℝ) • x := by
    rw [sub_zero]; module
  intro hle
  simp only [compositeBalancedLoss_def, id_eq, h1, h2, sub_self, norm_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_add, sub_zero, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)] at hle
  rw [deriv_id] at hle
  ring_nf at hle
  linarith

end Lemma3_1

/-! ### 2. Composite Tilted Density $f^*_Z$ and Expectation Identities -/

section CompositeTilted

/-- Normalizing constant $K_Z = \mathbb{E}_0[\ell'((1 - \omega) \|X\|^2)]$ for the tilted density
$f^*_Z$ under composite loss $\ell$ satisfying **C3**. -/
def compositeTiltingNormConst (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ω : ℝ) (f ℓ : ℝ → ℝ) : ℝ :=
  ∫ x : E, (Set.Ioi (0 : ℝ)).indicator (deriv ℓ) ((1 - ω) * ‖x‖ ^ 2)
    ∂sphericalLocationMeasure f (0 : E)

/-- Definitional unfolding of `Papers.arxiv_2102_13083.compositeTiltingNormConst`. -/
lemma compositeTiltingNormConst_def (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (ω : ℝ) (f ℓ : ℝ → ℝ) :
    compositeTiltingNormConst E ω f ℓ =
      ∫ x : E, (Set.Ioi (0 : ℝ)).indicator (deriv ℓ) ((1 - ω) * ‖x‖ ^ 2)
        ∂sphericalLocationMeasure f (0 : E) := rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integrable_sphericalDensity_mul {g : ℝ → ℝ} (hg : IsSphericalLocationDensity g E)
    (θ : E) {φ : E → ℝ} (hφ : Integrable φ (sphericalLocationMeasure g θ)) :
    Integrable (fun x : E ↦ g (‖x - θ‖ ^ 2) * φ x) volume := by
  have hgm : Measurable (fun x : E ↦ g (‖x - θ‖ ^ 2)) := hg.measurable.comp (by fun_prop)
  have hgnn : 0 ≤ᵐ[volume] fun x : E ↦ g (‖x - θ‖ ^ 2) :=
    ae_of_all _ fun _ ↦ hg.nonneg _ (sq_nonneg _)
  rw [sphericalLocationMeasure_def] at hφ
  simpa [smul_eq_mul] using (TauCeti.Probability.integrable_withDensity_ofReal_iff
    hgm.aemeasurable hgnn).mp hφ

private lemma integrable_of_sphericalDensity_mul {g : ℝ → ℝ} (hg : IsSphericalLocationDensity g E)
    (θ : E) {φ : E → ℝ} (hφ : Integrable (fun x : E ↦ g (‖x - θ‖ ^ 2) * φ x) volume) :
    Integrable φ (sphericalLocationMeasure g θ) := by
  have hgm : Measurable (fun x : E ↦ g (‖x - θ‖ ^ 2)) := hg.measurable.comp (by fun_prop)
  have hgnn : 0 ≤ᵐ[volume] fun x : E ↦ g (‖x - θ‖ ^ 2) :=
    ae_of_all _ fun _ ↦ hg.nonneg _ (sq_nonneg _)
  rw [sphericalLocationMeasure_def]
  exact (TauCeti.Probability.integrable_withDensity_ofReal_iff
    hgm.aemeasurable hgnn).mpr (by simpa [smul_eq_mul] using hφ)

/-- When `Nontrivial E` and `ω < 1`, `compositeTiltingNormConst E ω f ℓ` equals the integral of
`deriv ℓ ((1 - ω) * ‖x‖ ^ 2)` under `sphericalLocationMeasure f 0`. -/
theorem compositeTiltingNormConst_eq_integral_deriv [Nontrivial E] {ω : ℝ} (hω : ω < 1)
    (f ℓ : ℝ → ℝ) :
    compositeTiltingNormConst E ω f ℓ =
      ∫ x : E, deriv ℓ ((1 - ω) * ‖x‖ ^ 2) ∂sphericalLocationMeasure f (0 : E) := by
  rw [compositeTiltingNormConst_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_ne_zero_sphericalLocationMeasure f (0 : E)] with x hx
  have hpos : 0 < (1 - ω) * ‖x‖ ^ 2 :=
    mul_pos (sub_pos.mpr hω) (sq_pos_of_pos (norm_pos_iff.mpr hx))
  rw [Set.indicator_of_mem hpos]

/-- Tilted density $f^*_Z(t) = \ell'((1 - \omega) t) f(t) / K_Z$ on `(0, ∞)` and `0` on `(-∞, 0]`.
-/
def compositeTiltedDensity (ω : ℝ) (f ℓ : ℝ → ℝ) (KZ t : ℝ) : ℝ :=
  ((Set.Ioi (0 : ℝ)).indicator (deriv ℓ) ((1 - ω) * t) * f t) / KZ

/-- Definitional unfolding of `Papers.arxiv_2102_13083.compositeTiltedDensity`. -/
lemma compositeTiltedDensity_def (ω : ℝ) (f ℓ : ℝ → ℝ) (KZ t : ℝ) :
    compositeTiltedDensity ω f ℓ KZ t =
      ((Set.Ioi (0 : ℝ)).indicator (deriv ℓ) ((1 - ω) * t) * f t) / KZ := rfl

@[simp, grind =] lemma compositeTiltedDensity_of_pos {ω : ℝ} (hω : ω < 1) (f ℓ : ℝ → ℝ) (KZ : ℝ)
    {t : ℝ} (ht : 0 < t) :
    compositeTiltedDensity ω f ℓ KZ t = deriv ℓ ((1 - ω) * t) * f t / KZ := by
  rw [compositeTiltedDensity_def, Set.indicator_of_mem (mul_pos (sub_pos.mpr hω) ht)]

@[simp, grind =] lemma compositeTiltedDensity_of_nonpos {ω : ℝ} (hω : ω < 1) (f ℓ : ℝ → ℝ) (KZ : ℝ)
    {t : ℝ} (ht : t ≤ 0) :
    compositeTiltedDensity ω f ℓ KZ t = 0 := by
  have hle : (1 - ω) * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hω.le) ht
  rw [compositeTiltedDensity_def, Set.indicator_of_notMem (not_lt.mpr hle), zero_mul, zero_div]

theorem integrable_indicator_deriv_composite {ω : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1)
    {f ℓ : ℝ → ℝ} (hf : IsSphericalLocationDensity f E)
    (hinv0 : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (sphericalLocationMeasure f (0 : E)))
    (hℓ : IsCompositeLossFn ℓ) (θ : E) :
    Integrable (fun x : E ↦ (Set.Ioi (0 : ℝ)).indicator (deriv ℓ) ((1 - ω) * ‖x - θ‖ ^ 2))
      (sphericalLocationMeasure f θ) := by
  have h1ω : 0 < 1 - ω := sub_pos.mpr hω.2
  have : IsProbabilityMeasure (sphericalLocationMeasure f θ) :=
    isProbabilityMeasure_sphericalLocationMeasure hf θ
  have hinv_sub : Integrable (fun x : E ↦ (‖x - θ‖ ^ 2)⁻¹) (sphericalLocationMeasure f θ) := by
    rw [← sphericalLocationMeasure_map_add f θ]
    refine (integrable_map_measure
      (by fun_prop : Measurable fun x : E ↦ (‖x - θ‖ ^ 2)⁻¹).aestronglyMeasurable
      (measurable_add_const θ).aemeasurable).mpr ?_
    simpa only [Function.comp_def, add_sub_cancel_right] using hinv0
  have hm : Measurable (fun x : E ↦
      (Set.Ioi (0 : ℝ)).indicator (deriv ℓ) ((1 - ω) * ‖x - θ‖ ^ 2)) :=
    hℓ.measurable_deriv_Ioi.comp (by fun_prop)
  refine ((integrable_const (deriv ℓ 1)).add (hinv_sub.const_mul (ℓ 1 / (1 - ω)))).mono'
    hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have hd1 : 0 ≤ deriv ℓ 1 := (hℓ.deriv_pos 1 zero_lt_one).le
  have hl1 : 0 ≤ ℓ 1 := hℓ.nonneg zero_le_one
  simp only [Pi.add_apply]
  by_cases hx : (1 - ω) * ‖x - θ‖ ^ 2 ∈ Set.Ioi (0 : ℝ)
  · rw [Set.indicator_of_mem hx, Real.norm_of_nonneg (hℓ.deriv_pos _ hx).le]
    have hbd := hℓ.deriv_le_add_div hx
    have hdiv : ℓ 1 / ((1 - ω) * ‖x - θ‖ ^ 2) = (ℓ 1 / (1 - ω)) * (‖x - θ‖ ^ 2)⁻¹ := by
      field_simp [h1ω.ne']
    linarith [hbd, hdiv]
  · rw [Set.indicator_of_notMem hx, norm_zero]
    exact add_nonneg hd1 (mul_nonneg (div_nonneg hl1 h1ω.le) (inv_nonneg.mpr (sq_nonneg _)))

theorem compositeTiltingNormConst_pos [Nontrivial E] {ω : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1)
    {f ℓ : ℝ → ℝ} (hf : IsSphericalLocationDensity f E)
    (hinv0 : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (sphericalLocationMeasure f (0 : E)))
    (hℓ : IsCompositeLossFn ℓ) :
    0 < compositeTiltingNormConst E ω f ℓ := by
  have : IsProbabilityMeasure (sphericalLocationMeasure f (0 : E)) := hf.isProbabilityMeasure_zero
  rw [compositeTiltingNormConst_def]
  have hint : Integrable (fun x : E ↦ (Set.Ioi (0 : ℝ)).indicator (deriv ℓ) ((1 - ω) * ‖x‖ ^ 2))
      (sphericalLocationMeasure f (0 : E)) := by
    simpa only [sub_zero] using integrable_indicator_deriv_composite hω hf hinv0 hℓ (0 : E)
  have hnn : (fun _ : E ↦ (0 : ℝ)) ≤ᵐ[sphericalLocationMeasure f (0 : E)]
      fun x : E ↦ (Set.Ioi (0 : ℝ)).indicator (deriv ℓ) ((1 - ω) * ‖x‖ ^ 2) := by
    refine ae_of_all _ fun x ↦ ?_
    dsimp only
    by_cases hx : (1 - ω) * ‖x‖ ^ 2 ∈ Set.Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hx]; exact (hℓ.deriv_pos _ hx).le
    · rw [Set.indicator_of_notMem hx]
  refine (integral_pos_iff_support_of_nonneg_ae hnn hint).mpr ?_
  have hae_pos : ∀ᵐ x ∂sphericalLocationMeasure f (0 : E), x ∈ Function.support
      (fun y : E ↦ (Set.Ioi (0 : ℝ)).indicator (deriv ℓ) ((1 - ω) * ‖y‖ ^ 2)) := by
    filter_upwards [ae_ne_zero_sphericalLocationMeasure f (0 : E)] with x hx
    have hpos : 0 < (1 - ω) * ‖x‖ ^ 2 :=
      mul_pos (sub_pos.mpr hω.2) (sq_pos_of_pos (norm_pos_iff.mpr hx))
    rw [Function.mem_support, Set.indicator_of_mem hpos]
    exact (hℓ.deriv_pos _ hpos).ne'
  have hmeas_one : sphericalLocationMeasure f (0 : E) (Function.support
      (fun y : E ↦ (Set.Ioi (0 : ℝ)).indicator (deriv ℓ) ((1 - ω) * ‖y‖ ^ 2))) = 1 := by
    rw [← measure_univ (μ := sphericalLocationMeasure f (0 : E))]
    exact measure_congr (eventuallyEqSet_univ.mpr hae_pos)
  rw [hmeas_one]; exact zero_lt_one

/-- The tilted density $f^*_Z(t) = \ell'((1 - \omega) t) f(t) / K_Z$ satisfies
`IsSphericalLocationDensity` whenever `Nontrivial E`, `ω ∈ [0, 1)`, `E₀[‖X‖⁻²] < ∞`, and `ℓ`
satisfies **C3**. -/
theorem isSphericalLocationDensity_compositeTiltedDensity [Nontrivial E] {ω : ℝ}
    (hω : ω ∈ Set.Ico (0 : ℝ) 1) {f ℓ : ℝ → ℝ} (hf : IsSphericalLocationDensity f E)
    (hinv0 : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (sphericalLocationMeasure f (0 : E)))
    (hℓ : IsCompositeLossFn ℓ) :
    IsSphericalLocationDensity
      (compositeTiltedDensity ω f ℓ (compositeTiltingNormConst E ω f ℓ)) E := by
  set KZ := compositeTiltingNormConst E ω f ℓ
  have hK : 0 < KZ := compositeTiltingNormConst_pos hω hf hinv0 hℓ
  have hm : Measurable (compositeTiltedDensity ω f ℓ KZ) := by
    change Measurable fun t ↦ ((Set.Ioi (0 : ℝ)).indicator (deriv ℓ) ((1 - ω) * t) * f t) / KZ
    exact ((hℓ.measurable_deriv_Ioi.comp (by fun_prop)).mul hf.measurable).div_const KZ
  have hnn : ∀ t ≥ 0, 0 ≤ compositeTiltedDensity ω f ℓ KZ t := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | htpos
    · rw [compositeTiltedDensity_of_nonpos hω.2 f ℓ KZ le_rfl]
    · rw [compositeTiltedDensity_of_pos hω.2 f ℓ KZ htpos]
      exact div_nonneg (mul_nonneg (hℓ.deriv_pos _ (mul_pos (sub_pos.mpr hω.2) htpos)).le
        (hf.nonneg t ht)) hK.le
  refine ⟨hm, hnn, ⟨?_⟩⟩
  rw [sphericalLocationMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  simp only [sub_zero]
  have hf_meas : Measurable (fun x : E ↦ f (‖x‖ ^ 2)) := hf.measurable.comp (by fun_prop)
  have hint_deriv : Integrable
      (fun x : E ↦ (Set.Ioi (0 : ℝ)).indicator (deriv ℓ) ((1 - ω) * ‖x‖ ^ 2) / KZ)
      (sphericalLocationMeasure f (0 : E)) := by
    simpa only [sub_zero] using
      (integrable_indicator_deriv_composite hω hf hinv0 hℓ (0 : E)).div_const KZ
  have hdiv_int : ∫ x : E, (Set.Ioi (0 : ℝ)).indicator (deriv ℓ) ((1 - ω) * ‖x‖ ^ 2) / KZ
      ∂sphericalLocationMeasure f (0 : E) = 1 := by
    rw [integral_div, ← compositeTiltingNormConst_def, div_self hK.ne']
  have hlint_one : (∫⁻ x : E,
      ENNReal.ofReal ((Set.Ioi (0 : ℝ)).indicator (deriv ℓ) ((1 - ω) * ‖x‖ ^ 2) / KZ)
        ∂sphericalLocationMeasure f (0 : E)) = 1 := by
    have hnn_d : ∀ x : E,
        0 ≤ (Set.Ioi (0 : ℝ)).indicator (deriv ℓ) ((1 - ω) * ‖x‖ ^ 2) / KZ := fun x ↦ by
      by_cases hx : (1 - ω) * ‖x‖ ^ 2 ∈ Set.Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hx]; exact div_nonneg (hℓ.deriv_pos _ hx).le hK.le
      · rw [Set.indicator_of_notMem hx, zero_div]
    rw [← ofReal_integral_eq_lintegral_ofReal hint_deriv (ae_of_all _ hnn_d), hdiv_int,
      ENNReal.ofReal_one]
  have hwd : (∫⁻ x : E, ENNReal.ofReal (compositeTiltedDensity ω f ℓ KZ (‖x‖ ^ 2)) ∂volume) =
      ∫⁻ x : E, ENNReal.ofReal ((Set.Ioi (0 : ℝ)).indicator (deriv ℓ) ((1 - ω) * ‖x‖ ^ 2) / KZ)
        ∂sphericalLocationMeasure f (0 : E) := by
    rw [sphericalLocationMeasure_def]
    simp only [sub_zero]
    have hmul := lintegral_withDensity_eq_lintegral_mul₀' (μ := (volume : Measure E))
      (f := fun x : E ↦ ENNReal.ofReal (f (‖x‖ ^ 2)))
      (g := fun x : E ↦
        ENNReal.ofReal ((Set.Ioi (0 : ℝ)).indicator (deriv ℓ) ((1 - ω) * ‖x‖ ^ 2) / KZ))
      hf_meas.ennreal_ofReal.aemeasurable
      (((hℓ.measurable_deriv_Ioi.comp (by fun_prop)).div_const KZ).ennreal_ofReal.aemeasurable)
    rw [hmul]
    refine lintegral_congr fun x ↦ ?_
    simp only [Pi.mul_apply, compositeTiltedDensity_def]
    have hf0 : 0 ≤ f (‖x‖ ^ 2) := hf.nonneg _ (sq_nonneg _)
    rw [← ENNReal.ofReal_mul hf0, show f (‖x‖ ^ 2) *
        ((Set.Ioi (0 : ℝ)).indicator (deriv ℓ) ((1 - ω) * ‖x‖ ^ 2) / KZ) =
      ((Set.Ioi (0 : ℝ)).indicator (deriv ℓ) ((1 - ω) * ‖x‖ ^ 2) * f (‖x‖ ^ 2)) / KZ by ring]
  rw [hwd, hlint_one]

/-- Integrability of `z ↦ ‖z - θ‖ ^ 2` under the composite tilted law $f^*_Z$ follows directly
from $\mathbb{E}_0[\|X\|^2] < \infty$ and $\ell'(t) \le \ell'(1) + \ell(1)/t$. -/
theorem integrable_sq_norm_sub_compositeTilted [Nontrivial E] {ω : ℝ}
    (hω : ω ∈ Set.Ico (0 : ℝ) 1) {f ℓ : ℝ → ℝ} (hf : IsSphericalLocationDensity f E)
    (hnorm_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) (sphericalLocationMeasure f (0 : E)))
    (hinv0 : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (sphericalLocationMeasure f (0 : E)))
    (hℓ : IsCompositeLossFn ℓ) (θ : E) :
    Integrable (fun z : E ↦ ‖z - θ‖ ^ 2) (sphericalLocationMeasure
      (compositeTiltedDensity ω f ℓ (compositeTiltingNormConst E ω f ℓ)) θ) := by
  set KZ := compositeTiltingNormConst E ω f ℓ
  have hK : 0 < KZ := compositeTiltingNormConst_pos hω hf hinv0 hℓ
  have h1ω : 0 < 1 - ω := sub_pos.mpr hω.2
  set fZ := compositeTiltedDensity ω f ℓ KZ
  have hfZ := isSphericalLocationDensity_compositeTiltedDensity hω hf hinv0 hℓ
  have hnorm_θ : Integrable (fun x : E ↦ ‖x - θ‖ ^ 2) (sphericalLocationMeasure f θ) :=
    integrable_sq_norm_sub_sphericalLocationMeasure hnorm_sq θ
  have hnorm_vol : Integrable (fun x : E ↦ f (‖x - θ‖ ^ 2) * ‖x - θ‖ ^ 2) volume :=
    integrable_sphericalDensity_mul hf θ hnorm_θ
  have hone_vol : Integrable (fun x : E ↦ f (‖x - θ‖ ^ 2) * (1 : ℝ)) volume := by
    have : IsProbabilityMeasure (sphericalLocationMeasure f θ) :=
      isProbabilityMeasure_sphericalLocationMeasure hf θ
    exact integrable_sphericalDensity_mul hf θ (integrable_const (1 : ℝ))
  have hmaj_vol : Integrable (fun x : E ↦ (deriv ℓ 1 / KZ) * (f (‖x - θ‖ ^ 2) * ‖x - θ‖ ^ 2) +
      (ℓ 1 / ((1 - ω) * KZ)) * (f (‖x - θ‖ ^ 2) * (1 : ℝ))) volume :=
    (hnorm_vol.const_mul _).add (hone_vol.const_mul _)
  have hfZ_meas : Measurable (fun x : E ↦ fZ (‖x - θ‖ ^ 2)) := hfZ.measurable.comp (by fun_prop)
  have hvol_Z : Integrable (fun z : E ↦ fZ (‖z - θ‖ ^ 2) * ‖z - θ‖ ^ 2) volume := by
    refine hmaj_vol.mono' ((hfZ_meas.mul (by fun_prop)).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    have hz0 : 0 ≤ fZ (‖z - θ‖ ^ 2) := hfZ.nonneg _ (sq_nonneg _)
    have hl1 : 0 ≤ ℓ 1 := hℓ.nonneg zero_le_one
    rw [Real.norm_of_nonneg (mul_nonneg hz0 (sq_nonneg _))]
    rcases eq_or_ne z θ with rfl | hne
    · simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        mul_zero, zero_add]
      exact mul_nonneg (div_nonneg hl1 (mul_nonneg h1ω.le hK.le))
        (mul_nonneg (hf.nonneg 0 le_rfl) zero_le_one)
    · have hsq_pos : 0 < ‖z - θ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
      have harg_pos : 0 < (1 - ω) * ‖z - θ‖ ^ 2 := mul_pos h1ω hsq_pos
      dsimp only [fZ]
      rw [compositeTiltedDensity_of_pos hω.2 f ℓ KZ hsq_pos]
      have hbd := hℓ.deriv_le_add_div harg_pos
      set t : ℝ := ‖z - θ‖ ^ 2
      have hf0 : 0 ≤ f t := hf.nonneg t hsq_pos.le
      calc (deriv ℓ ((1 - ω) * t) * f t / KZ) * t
          ≤ ((deriv ℓ 1 + ℓ 1 / ((1 - ω) * t)) * f t / KZ) * t := by gcongr
        _ = (deriv ℓ 1 / KZ) * (f t * t) + (ℓ 1 / ((1 - ω) * KZ)) * (f t * 1) := by
            field_simp [hK.ne', h1ω.ne', hsq_pos.ne']
  exact integrable_of_sphericalDensity_mul hfZ θ hvol_Z

/-- Exact expectation identity under the composite tilted density:
$\mathbb{E}_\theta[\ell'((1 - \omega)\|X - \theta\|^2) \varphi(X)] =
K_Z \mathbb{E}_\theta[\varphi(Z)]$. -/
theorem integral_indicator_deriv_composite_mul_eq [Nontrivial E] {ω : ℝ}
    (hω : ω ∈ Set.Ico (0 : ℝ) 1) {f ℓ : ℝ → ℝ} (hf : IsSphericalLocationDensity f E)
    (hinv0 : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (sphericalLocationMeasure f (0 : E)))
    (hℓ : IsCompositeLossFn ℓ) (θ : E) (φ : E → ℝ) :
    ∫ x : E, (Set.Ioi (0 : ℝ)).indicator (deriv ℓ) ((1 - ω) * ‖x - θ‖ ^ 2) * φ x
        ∂sphericalLocationMeasure f θ =
      compositeTiltingNormConst E ω f ℓ *
        ∫ z : E, φ z ∂sphericalLocationMeasure
          (compositeTiltedDensity ω f ℓ (compositeTiltingNormConst E ω f ℓ)) θ := by
  set KZ := compositeTiltingNormConst E ω f ℓ
  have hK : 0 < KZ := compositeTiltingNormConst_pos hω hf hinv0 hℓ
  set fZ := compositeTiltedDensity ω f ℓ KZ
  have hfZ := isSphericalLocationDensity_compositeTiltedDensity hω hf hinv0 hℓ
  have hf_meas : Measurable (fun x : E ↦ f (‖x - θ‖ ^ 2)) := hf.measurable.comp (by fun_prop)
  have hf_nn : 0 ≤ᵐ[volume] fun x : E ↦ f (‖x - θ‖ ^ 2) :=
    ae_of_all _ fun _ ↦ hf.nonneg _ (sq_nonneg _)
  have hfZ_meas : Measurable (fun x : E ↦ fZ (‖x - θ‖ ^ 2)) := hfZ.measurable.comp (by fun_prop)
  have hfZ_nn : 0 ≤ᵐ[volume] fun x : E ↦ fZ (‖x - θ‖ ^ 2) :=
    ae_of_all _ fun _ ↦ hfZ.nonneg _ (sq_nonneg _)
  rw [sphericalLocationMeasure_def, sphericalLocationMeasure_def,
    TauCeti.Probability.integral_withDensity_ofReal hf_meas.aemeasurable hf_nn,
    TauCeti.Probability.integral_withDensity_ofReal hfZ_meas.aemeasurable hfZ_nn,
    ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only [fZ, compositeTiltedDensity_def, smul_eq_mul]
  field_simp [hK.ne']

end CompositeTilted

/-! ### 3. Cutoffs (``) and Theorem 3.1 (``) -/

section Theorem3_1

variable {Θ E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]

/-- Measurable estimators with integrable composite balanced loss under `P θ` for all `θ`. -/
def CompositeBalancedIntegrable (ω : ℝ) (ℓ : ℝ → ℝ) (δ₀ : E → E) (γ : Θ → E)
    (P : Θ → Measure E) : Set (E → E) :=
  {δ : E → E | Measurable δ ∧
    ∀ θ, Integrable (fun x ↦ compositeBalancedLoss ω ℓ δ₀ γ θ x (δ x)) (P θ)}

end Theorem3_1

section CompositeDominance

/-- Dominance cutoff (``) in Theorem 3.1:
$$a_0 = \frac{2 (d - 2) / d}{\mathbb{E}^*_0[\|Z\|^{-2}]}.$$ -/
def compositeCutoff (ω : ℝ) (f ℓ : ℝ → ℝ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : ℝ :=
  2 * (((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ)) /
    ∫ z : E, (‖z‖ ^ 2)⁻¹ ∂sphericalLocationMeasure
      (compositeTiltedDensity ω f ℓ (compositeTiltingNormConst E ω f ℓ)) (0 : E)

/-- Definitional unfolding of `Papers.arxiv_2102_13083.compositeCutoff`. -/
lemma compositeCutoff_def (ω : ℝ) (f ℓ : ℝ → ℝ) (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    compositeCutoff ω f ℓ E =
      2 * (((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ)) /
        ∫ z : E, (‖z‖ ^ 2)⁻¹ ∂sphericalLocationMeasure
          (compositeTiltedDensity ω f ℓ (compositeTiltingNormConst E ω f ℓ)) (0 : E) := rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Ratio representation (``):
$$a_0 = \frac{2(d - 2)}{d} \frac{\mathbb{E}_0[\ell'((1 - \omega) \|X\|^2)]}
{\mathbb{E}_0[\ell'((1 - \omega) \|X\|^2) / \|X\|^2]}.$$ -/
theorem compositeCutoff_eq_ratio [Nontrivial E] {ω : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1)
    {f ℓ : ℝ → ℝ} (hf : IsSphericalLocationDensity f E)
    (hinv0 : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (sphericalLocationMeasure f (0 : E)))
    (hℓ : IsCompositeLossFn ℓ) :
    compositeCutoff ω f ℓ E =
      2 * (((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ)) *
        (∫ x : E, (Set.Ioi (0 : ℝ)).indicator (deriv ℓ) ((1 - ω) * ‖x‖ ^ 2)
          ∂sphericalLocationMeasure f (0 : E)) /
        (∫ x : E, (Set.Ioi (0 : ℝ)).indicator (deriv ℓ) ((1 - ω) * ‖x‖ ^ 2) / ‖x‖ ^ 2
          ∂sphericalLocationMeasure f (0 : E)) := by
  have hK := compositeTiltingNormConst_pos hω hf hinv0 hℓ
  have hid := integral_indicator_deriv_composite_mul_eq hω hf hinv0 hℓ (0 : E)
    (fun z : E ↦ (‖z‖ ^ 2)⁻¹)
  have hid' : (∫ x : E, (Set.Ioi (0 : ℝ)).indicator (deriv ℓ) ((1 - ω) * ‖x‖ ^ 2) / ‖x‖ ^ 2
        ∂sphericalLocationMeasure f (0 : E)) =
      compositeTiltingNormConst E ω f ℓ *
        ∫ z : E, (‖z‖ ^ 2)⁻¹ ∂sphericalLocationMeasure
          (compositeTiltedDensity ω f ℓ (compositeTiltingNormConst E ω f ℓ)) (0 : E) := by
    simpa only [sub_zero, div_eq_mul_inv] using hid
  rw [compositeCutoff_def, hid', ← compositeTiltingNormConst_def]
  set IZ := ∫ z : E, (‖z‖ ^ 2)⁻¹ ∂sphericalLocationMeasure
    (compositeTiltedDensity ω f ℓ (compositeTiltingNormConst E ω f ℓ)) (0 : E)
  by_cases hIZ : IZ = 0
  · simp [hIZ]
  · field_simp [hK.ne', hIZ]

/-- Remark 3.1: when $\ell = \rho = \mathrm{id}$, `compositeCutoff ω f id E` equals
`additiveCutoff₁ ω f id E`. -/
theorem compositeCutoff_id_eq_additiveCutoff₁ [Nontrivial E] {ω : ℝ}
    (hω : ω ∈ Set.Ico (0 : ℝ) 1) {f : ℝ → ℝ} (hf : IsSphericalLocationDensity f E) :
    compositeCutoff ω f id E = additiveCutoff₁ ω f id E := by
  have hdw_id : derivWithin (id : ℝ → ℝ) (Set.Ici 0) 0 = 1 :=
    (hasDerivAt_id (0 : ℝ)).hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici 0)
  have hKa : additiveTiltingNormConst E f id = 1 := by
    rw [additiveTiltingNormConst_eq_integral_deriv]
    have : IsProbabilityMeasure (sphericalLocationMeasure f (0 : E)) :=
      hf.isProbabilityMeasure_zero
    simp
  have hKc : compositeTiltingNormConst E ω f id = 1 := by
    rw [compositeTiltingNormConst_eq_integral_deriv hω.2]
    have : IsProbabilityMeasure (sphericalLocationMeasure f (0 : E)) :=
      hf.isProbabilityMeasure_zero
    simp
  have hfa : additiveTiltedDensity f id 1 =
      fun t ↦ (Set.Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) t * f t := by
    ext t; simp [additiveTiltedDensity_def]
  have hfc : compositeTiltedDensity ω f id 1 =
      fun t ↦ (Set.Ioi (0 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) t * f t := by
    ext t
    rw [compositeTiltedDensity_def, div_one]
    by_cases ht : 0 < t
    · have hpos : (1 - ω) * t ∈ Set.Ioi (0 : ℝ) := mul_pos (sub_pos.mpr hω.2) ht
      rw [Set.indicator_of_mem hpos, Set.indicator_of_mem ht]
      simp
    · have hle : (1 - ω) * t ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hω.2.le) (not_lt.mp ht)
      rw [Set.indicator_of_notMem (not_lt.mpr hle), Set.indicator_of_notMem ht]
  rw [compositeCutoff_def, additiveCutoff₁_def]
  dsimp only
  simp only [hKc, hKa, hfc, hfa, hdw_id, mul_one, one_mul, add_sub_cancel]

/-- Remark 3.1: when $\omega = 0$ and $\rho$ satisfies **C1**, `compositeCutoff 0 f ρ E` equals
`additiveCutoff₁ 0 f ρ E`. -/
theorem compositeCutoff_zero_weight_eq_additiveCutoff₁ [Nontrivial E] {f ρ : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E) (hρ : IsAdditiveLossFn ρ) :
    compositeCutoff 0 f ρ E = additiveCutoff₁ 0 f ρ E := by
  have hK : compositeTiltingNormConst E 0 f ρ = additiveTiltingNormConst E f ρ := by
    simp only [compositeTiltingNormConst_def, additiveTiltingNormConst_def, sub_zero, one_mul]
  have hfZ : compositeTiltedDensity 0 f ρ (additiveTiltingNormConst E f ρ) =
      additiveTiltedDensity f ρ (additiveTiltingNormConst E f ρ) := by
    ext t
    simp only [compositeTiltedDensity_def, additiveTiltedDensity_def, sub_zero, one_mul]
  rw [compositeCutoff_def, hK, hfZ, additiveCutoff₁_zero_weight hf hρ]

/-- Both `id` and `baranchikEstimator ω a s` belong to `CompositeBalancedIntegrable` under the
hypotheses of Theorem 3.1 (`hnorm_sq` and `hinv_norm_sq`). -/
theorem baranchikEstimator_mem_compositeBalancedIntegrable (hd : 4 ≤ Module.finrank ℝ E)
    {ω : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1) {f ℓ s : ℝ → ℝ} (hf : IsSphericalLocationDensity f E)
    (hnorm_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) (sphericalLocationMeasure f (0 : E)))
    (hinv_norm_sq : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (sphericalLocationMeasure f (0 : E)))
    (hℓ : IsCompositeLossFn ℓ) (hs : IsBaranchikWeight s) (a : ℝ) :
    baranchikEstimator ω a s ∈
        CompositeBalancedIntegrable ω ℓ id id (sphericalLocationMeasure (E := E) f) ∧
      id ∈ CompositeBalancedIntegrable ω ℓ id id (sphericalLocationMeasure (E := E) f) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have hm_δ : Measurable (baranchikEstimator ω a s : E → E) :=
    measurable_baranchikEstimator ω a hs
  let ℓm : ℝ → ℝ := fun t ↦ if 0 ≤ t then ℓ t else ℓ 0
  have hℓm_mono : Monotone ℓm := by
    intro x y hxy
    by_cases hx : 0 ≤ x
    · have hy : 0 ≤ y := le_trans hx hxy
      simp only [ℓm, ite_eq_left hx, ite_eq_left hy]; exact hℓ.monotoneOn hx hy hxy
    · by_cases hy : 0 ≤ y
      · simp only [ℓm, ite_eq_right hx, ite_eq_left hy]; exact hℓ.monotoneOn le_rfl hy hy
      · simp only [ℓm, ite_eq_right hx, ite_eq_right hy, le_refl]
  have hℓm : Measurable ℓm := hℓm_mono.measurable
  have hnorm_θ : ∀ θ : E, Integrable (fun x : E ↦ ‖x - θ‖ ^ 2) (sphericalLocationMeasure f θ) :=
    fun θ ↦ integrable_sq_norm_sub_sphericalLocationMeasure hnorm_sq θ
  have hid_mem :
      id ∈ CompositeBalancedIntegrable ω ℓ id id (sphericalLocationMeasure (E := E) f) := by
    refine ⟨measurable_id, fun θ ↦ ?_⟩
    have : IsProbabilityMeasure (sphericalLocationMeasure f θ) :=
      isProbabilityMeasure_sphericalLocationMeasure hf θ
    have hm_loss : Measurable (fun x : E ↦ compositeBalancedLoss ω ℓ id id θ x (id x)) := by
      have heq : (fun x : E ↦ compositeBalancedLoss ω ℓ id id θ x (id x)) =
          fun x : E ↦ ℓm ((1 - ω) * ‖x - θ‖ ^ 2) := by
        ext x
        rw [compositeBalancedLoss_target]
        simp [ℓm, mul_nonneg (sub_nonneg.mpr hω.2.le) (sq_nonneg _)]
      rw [heq]; exact hℓm.comp (by fun_prop)
    refine ((integrable_const (ℓ 1)).add ((hnorm_θ θ).const_mul (deriv ℓ 1 * (1 - ω)))).mono'
      hm_loss.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have h1ω : 0 ≤ 1 - ω := sub_nonneg.mpr hω.2.le
    have hnn := hℓ.nonneg (mul_nonneg h1ω (sq_nonneg ‖x - θ‖))
    rw [compositeBalancedLoss_target, id_eq, id_eq, Real.norm_of_nonneg hnn]
    exact (hℓ.le_add_mul (mul_nonneg h1ω (sq_nonneg _))).trans_eq
      (by simp [Pi.add_apply, mul_assoc])
  refine ⟨⟨hm_δ, fun θ ↦ ?_⟩, hid_mem⟩
  have : IsProbabilityMeasure (sphericalLocationMeasure f θ) :=
    isProbabilityMeasure_sphericalLocationMeasure hf θ
  have hm_loss : Measurable (fun x : E ↦
      compositeBalancedLoss ω ℓ id id θ x (baranchikEstimator ω a s x)) := by
    have heq : (fun x : E ↦ compositeBalancedLoss ω ℓ id id θ x (baranchikEstimator ω a s x)) =
        fun x : E ↦ ℓm (ω * ‖baranchikEstimator ω a s x - x‖ ^ 2 +
          (1 - ω) * ‖baranchikEstimator ω a s x - θ‖ ^ 2) := by
      ext x
      have harg_nn : 0 ≤ ω * ‖baranchikEstimator ω a s x - x‖ ^ 2 +
          (1 - ω) * ‖baranchikEstimator ω a s x - θ‖ ^ 2 :=
        add_nonneg (mul_nonneg hω.1 (sq_nonneg _))
          (mul_nonneg (sub_nonneg.mpr hω.2.le) (sq_nonneg _))
      simp [compositeBalancedLoss_def, ℓm, harg_nn]
    rw [heq]; exact hℓm.comp (by fun_prop)
  have hinv_θ := integrable_inv_norm_sq_sphericalLocationMeasure hd hf hinv_norm_sq θ
  have hg_sq := norm_sq_baranchikShift_le_mul_inv_norm_sq (E := E) hs a
  have hMaj : Integrable (fun x : E ↦ ℓ 1 + deriv ℓ 1 *
      ((ω * (1 - ω) ^ 2 * a ^ 2 + 2 * (1 - ω) ^ 3 * a ^ 2) * (‖x‖ ^ 2)⁻¹ +
        2 * (1 - ω) * ‖x - θ‖ ^ 2)) (sphericalLocationMeasure f θ) :=
    (integrable_const (ℓ 1)).add
      (((hinv_θ.const_mul (ω * (1 - ω) ^ 2 * a ^ 2 + 2 * (1 - ω) ^ 3 * a ^ 2)).add
        ((hnorm_θ θ).const_mul (2 * (1 - ω)))).const_mul (deriv ℓ 1))
  refine hMaj.mono' hm_loss.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  have h1ω : 0 ≤ 1 - ω := sub_nonneg.mpr hω.2.le
  have hloss_nn := compositeBalancedLoss_nonneg hω (fun _ ht ↦ hℓ.nonneg ht) id id θ x
    (baranchikEstimator ω a s x)
  rw [Real.norm_of_nonneg hloss_nn, compositeBalancedLoss_def, id_eq, id_eq,
    baranchikEstimator_eq_add_smul_shift, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  have htri : ‖x + (1 - ω) • baranchikShift a s x - θ‖ ^ 2 ≤
      2 * ‖x - θ‖ ^ 2 + 2 * ((1 - ω) ^ 2 * ‖baranchikShift a s x‖ ^ 2) := by
    have h1 : x + (1 - ω) • baranchikShift a s x - θ =
        (x - θ) + (1 - ω) • baranchikShift a s x := by abel
    rw [h1]
    have h2 : ‖(x - θ) + (1 - ω) • baranchikShift a s x‖ ≤
        ‖x - θ‖ + ‖(1 - ω) • baranchikShift a s x‖ := norm_add_le _ _
    have h3 : ‖(1 - ω) • baranchikShift a s x‖ ^ 2 =
        (1 - ω) ^ 2 * ‖baranchikShift a s x‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) h2 2,
      sq_nonneg (‖x - θ‖ - ‖(1 - ω) • baranchikShift a s x‖)]
  have harg_le : ω * ((1 - ω) ^ 2 * ‖baranchikShift a s x‖ ^ 2) +
      (1 - ω) * ‖x + (1 - ω) • baranchikShift a s x - θ‖ ^ 2 ≤
      (ω * (1 - ω) ^ 2 * a ^ 2 + 2 * (1 - ω) ^ 3 * a ^ 2) * (‖x‖ ^ 2)⁻¹ +
        2 * (1 - ω) * ‖x - θ‖ ^ 2 := by
    have hg1 := hg_sq x
    nlinarith [mul_le_mul_of_nonneg_left hg1 (mul_nonneg hω.1 (sq_nonneg (1 - ω))),
      mul_le_mul_of_nonneg_left htri h1ω,
      mul_le_mul_of_nonneg_left hg1 (mul_nonneg h1ω (mul_nonneg two_pos.le (sq_nonneg (1 - ω))))]
  have hd1 : 0 ≤ deriv ℓ 1 := (hℓ.deriv_pos 1 zero_lt_one).le
  refine (hℓ.le_add_mul (add_nonneg (mul_nonneg hω.1 (by positivity))
    (mul_nonneg h1ω (sq_nonneg _)))).trans ?_
  have hlin := mul_le_mul_of_nonneg_left harg_le hd1
  linarith [hlin]

private lemma compositeBalancedRisk_baranchik_sub_id_bound (hd : 4 ≤ Module.finrank ℝ E)
    {ω : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1) {f ℓ s : ℝ → ℝ} (hf : IsSphericalLocationDensity f E)
    (hnorm_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) (sphericalLocationMeasure f (0 : E)))
    (hinv_norm_sq : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (sphericalLocationMeasure f (0 : E)))
    (hℓ : IsCompositeLossFn ℓ) (hs : IsBaranchikWeight s) {a : ℝ} (ha : 0 < a)
    (hinvZ_0 : Integrable (fun z : E ↦ (‖z‖ ^ 2)⁻¹) (sphericalLocationMeasure
      (compositeTiltedDensity ω f ℓ (compositeTiltingNormConst E ω f ℓ)) (0 : E))) (θ : E) :
    let KZ := compositeTiltingNormConst E ω f ℓ
    let fZ := compositeTiltedDensity ω f ℓ KZ
    compositeBalancedRisk ω ℓ id id (sphericalLocationMeasure (E := E) f)
        (baranchikEstimator ω a s) θ -
      compositeBalancedRisk ω ℓ id id (sphericalLocationMeasure (E := E) f) id θ ≤
      a * KZ * (1 - ω) ^ 2 *
        (∫ r : ℝ, r ^ 2 * ∫ u : sphere (0 : E) 1, radialShrinkageKernel s (θ + r • (u : E))
            ∂TauCeti.Probability.uniformSphereMeasure E ∂radialMeasure E fZ) *
        (a * (∫ z : E, (‖z‖ ^ 2)⁻¹ ∂sphericalLocationMeasure fZ (0 : E)) -
          2 * (((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ))) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  set P := sphericalLocationMeasure (E := E) f
  set KZ := compositeTiltingNormConst E ω f ℓ
  have hK : 0 < KZ := compositeTiltingNormConst_pos hω hf hinv_norm_sq hℓ
  set fZ := compositeTiltedDensity ω f ℓ KZ
  have hfZ := isSphericalLocationDensity_compositeTiltedDensity hω hf hinv_norm_sq hℓ
  have h1ω_pos : 0 < 1 - ω := sub_pos.mpr hω.2
  obtain ⟨⟨_, hδ_int⟩, ⟨_, hid_int⟩⟩ :=
    baranchikEstimator_mem_compositeBalancedIntegrable hd hω hf hnorm_sq hinv_norm_sq hℓ hs a
  have hinvZ_θ : Integrable (fun z : E ↦ (‖z‖ ^ 2)⁻¹) (sphericalLocationMeasure fZ θ) :=
    integrable_inv_norm_sq_sphericalLocationMeasure hd hfZ hinvZ_0 θ
  have hnormZ_θ : Integrable (fun z : E ↦ ‖z - θ‖ ^ 2) (sphericalLocationMeasure fZ θ) :=
    integrable_sq_norm_sub_compositeTilted hω hf hnorm_sq hinv_norm_sq hℓ θ
  have hker_Z : Integrable (radialShrinkageKernel s : E → ℝ) (sphericalLocationMeasure fZ θ) :=
    integrable_radialShrinkageKernel_of_inv_norm_sq hs hinvZ_θ
  have hg_sq_le := norm_sq_baranchikShift_le_mul_radialShrinkageKernel (E := E) hs a
  have hm_g : Measurable (baranchikShift a s : E → E) := measurable_baranchikShift a hs
  have hg_sq_Z : Integrable (fun z : E ↦ ‖baranchikShift a s z‖ ^ 2)
      (sphericalLocationMeasure fZ θ) := by
    refine (hker_Z.const_mul (a ^ 2)).mono' (by fun_prop) (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hg_sq_le z
  have hg_inner_Z : Integrable (fun z : E ↦ ⟪baranchikShift a s z, z - θ⟫_ℝ)
      (sphericalLocationMeasure fZ θ) :=
    integrable_inner_baranchikShift hs ha θ hinvZ_θ hnormZ_θ
  let Φ : E → ℝ := fun z ↦ ‖z + baranchikShift a s z - θ‖ ^ 2 - ‖z - θ‖ ^ 2
  have hΦ_eq_pt : ∀ z : E, Φ z = 2 * ⟪baranchikShift a s z, z - θ⟫_ℝ + ‖baranchikShift a s z‖ ^ 2 :=
    fun z ↦ by
      dsimp only [Φ]
      rw [show z + baranchikShift a s z - θ = (z - θ) + baranchikShift a s z by abel,
        norm_add_sq_real, real_inner_comm (z - θ)]
      ring
  have hΦ_Z : Integrable Φ (sphericalLocationMeasure fZ θ) := by
    have hΦ_fun : Φ = fun z : E ↦
        2 * ⟪baranchikShift a s z, z - θ⟫_ℝ + ‖baranchikShift a s z‖ ^ 2 :=
      funext hΦ_eq_pt
    rw [hΦ_fun]
    exact (hg_inner_Z.const_mul 2).add hg_sq_Z
  have hΦ_int := integral_indicator_deriv_composite_mul_eq hω hf hinv_norm_sq hℓ θ Φ
  have hpt : ∀ᵐ x : E ∂P θ,
      compositeBalancedLoss ω ℓ id id θ x (baranchikEstimator ω a s x) -
        compositeBalancedLoss ω ℓ id id θ x (id x) ≤
      (1 - ω) ^ 2 * ((Set.Ioi (0 : ℝ)).indicator (deriv ℓ) ((1 - ω) * ‖x - θ‖ ^ 2) * Φ x) := by
    filter_upwards [ae_ne_theta_sphericalLocationMeasure f θ] with x hx
    have hpos : (1 - ω) * ‖x - θ‖ ^ 2 ∈ Set.Ioi (0 : ℝ) :=
      mul_pos h1ω_pos (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx)))
    rw [Set.indicator_of_mem hpos, baranchikEstimator_eq_add_smul_shift]
    simpa only [id_eq, Φ, mul_assoc] using
      compositeBalancedLoss_sub_le hω hℓ id (baranchikShift a s) id θ x hx
  have hint_rhs : Integrable (fun x : E ↦ (1 - ω) ^ 2 *
      ((Set.Ioi (0 : ℝ)).indicator (deriv ℓ) ((1 - ω) * ‖x - θ‖ ^ 2) * Φ x)) (P θ) := by
    have heq_vol : ∀ x : E,
        f (‖x - θ‖ ^ 2) * ((Set.Ioi (0 : ℝ)).indicator (deriv ℓ) ((1 - ω) * ‖x - θ‖ ^ 2) * Φ x) =
        KZ * (fZ (‖x - θ‖ ^ 2) * Φ x) := fun x ↦ by
      dsimp only [fZ, compositeTiltedDensity_def]; field_simp [hK.ne']
    have hf_meas : Measurable (fun x : E ↦ f (‖x - θ‖ ^ 2)) := hf.measurable.comp (by fun_prop)
    have hf_nn : 0 ≤ᵐ[volume] fun x : E ↦ f (‖x - θ‖ ^ 2) :=
      ae_of_all _ fun _ ↦ hf.nonneg _ (sq_nonneg _)
    have hfZ_meas : Measurable (fun x : E ↦ fZ (‖x - θ‖ ^ 2)) := hfZ.measurable.comp (by fun_prop)
    have hfZ_nn : 0 ≤ᵐ[volume] fun x : E ↦ fZ (‖x - θ‖ ^ 2) :=
      ae_of_all _ fun _ ↦ hfZ.nonneg _ (sq_nonneg _)
    have hvol_Φ : Integrable (fun x : E ↦ fZ (‖x - θ‖ ^ 2) * Φ x) volume := by
      simpa [smul_eq_mul] using (TauCeti.Probability.integrable_withDensity_ofReal_iff
        hfZ_meas.aemeasurable hfZ_nn).mp hΦ_Z
    have h_ind : Integrable
        (fun x : E ↦ (Set.Ioi (0 : ℝ)).indicator (deriv ℓ) ((1 - ω) * ‖x - θ‖ ^ 2) * Φ x)
        (P θ) := by
      rw [show P θ = sphericalLocationMeasure f θ from rfl, sphericalLocationMeasure_def]
      exact (TauCeti.Probability.integrable_withDensity_ofReal_iff hf_meas.aemeasurable hf_nn).mpr
        ((hvol_Φ.const_mul KZ).congr (ae_of_all _ fun x ↦ by
          simpa [smul_eq_mul] using (heq_vol x).symm))
    exact h_ind.const_mul _
  have hrisk_step1 :
      compositeBalancedRisk ω ℓ id id P (baranchikEstimator ω a s) θ -
        compositeBalancedRisk ω ℓ id id P id θ ≤
      (1 - ω) ^ 2 * KZ * (a ^ 2 *
          (∫ z : E, radialShrinkageKernel s z ∂sphericalLocationMeasure fZ θ) +
        2 * ∫ z : E, ⟪baranchikShift a s z, z - θ⟫_ℝ ∂sphericalLocationMeasure fZ θ) := by
    rw [compositeBalancedRisk_def, compositeBalancedRisk_def,
      ← integral_sub (hδ_int θ) (hid_int θ)]
    refine (integral_mono_ae ((hδ_int θ).sub (hid_int θ)) hint_rhs hpt).trans ?_
    rw [integral_const_mul, hΦ_int]
    have hΦ_split : ∫ z : E, Φ z ∂sphericalLocationMeasure fZ θ =
        2 * ∫ z : E, ⟪baranchikShift a s z, z - θ⟫_ℝ ∂sphericalLocationMeasure fZ θ +
        ∫ z : E, ‖baranchikShift a s z‖ ^ 2 ∂sphericalLocationMeasure fZ θ := by
      simp_rw [hΦ_eq_pt]
      rw [integral_add (hg_inner_Z.const_mul 2) hg_sq_Z, integral_const_mul]
    rw [hΦ_split]
    have hsq_le : ∫ z : E, ‖baranchikShift a s z‖ ^ 2 ∂sphericalLocationMeasure fZ θ ≤
        a ^ 2 * ∫ z : E, radialShrinkageKernel s z ∂sphericalLocationMeasure fZ θ := by
      rw [← integral_const_mul]
      exact integral_mono hg_sq_Z (hker_Z.const_mul _) hg_sq_le
    nlinarith [mul_le_mul_of_nonneg_left hsq_le (mul_nonneg (sq_nonneg (1 - ω)) hK.le)]
  have hshared := radialShrinkage_quadratic_add_inner_le hd hfZ hinvZ_0 hs ha zero_le_one
    zero_le_one θ hnormZ_θ
  simp only [one_mul, mul_one] at hshared
  calc compositeBalancedRisk ω ℓ id id P (baranchikEstimator ω a s) θ -
        compositeBalancedRisk ω ℓ id id P id θ
      ≤ (1 - ω) ^ 2 * KZ * _ := hrisk_step1
    _ ≤ (1 - ω) ^ 2 * KZ * _ := mul_le_mul_of_nonneg_left hshared (mul_nonneg (sq_nonneg _) hK.le)
    _ = _ := by ring

private lemma integrable_inv_norm_sq_of_compositeCutoff_pos {ω : ℝ} {f ℓ : ℝ → ℝ}
    (hcut : 0 < compositeCutoff ω f ℓ E) :
    Integrable (fun z : E ↦ (‖z‖ ^ 2)⁻¹)
      (sphericalLocationMeasure
        (compositeTiltedDensity ω f ℓ (compositeTiltingNormConst E ω f ℓ)) (0 : E)) := by
  by_contra hnot
  rw [compositeCutoff_def, integral_undef hnot, div_zero] at hcut
  exact lt_irrefl 0 hcut

/-- **Theorem 3.1 (``, Bochner cutoff form)**:
for `4 ≤ Module.finrank ℝ E`, `ω ∈ [0, 1)`, spherical density `f` with finite
$\mathbb{E}_0[\|X\|^2]$ and $\mathbb{E}_0[\|X\|^{-2}]$, `ℓ` satisfying **C3**, Baranchik weight
`s`, and `0 < a < compositeCutoff ω f ℓ E`, `baranchikEstimator ω a s` strictly dominates `id`
under `compositeBalancedRisk`. -/
theorem compositeBalancedRisk_baranchik_lt_id (hd : 4 ≤ Module.finrank ℝ E)
    {ω : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1) {f ℓ s : ℝ → ℝ} (hf : IsSphericalLocationDensity f E)
    (hnorm_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) (sphericalLocationMeasure f (0 : E)))
    (hinv_norm_sq : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (sphericalLocationMeasure f (0 : E)))
    (hℓ : IsCompositeLossFn ℓ) (hs : IsBaranchikWeight s) {a : ℝ} (ha_pos : 0 < a)
    (ha_lt : a < compositeCutoff ω f ℓ E) (θ : E) :
    compositeBalancedRisk ω ℓ id id (sphericalLocationMeasure (E := E) f)
        (baranchikEstimator ω a s) θ <
      compositeBalancedRisk ω ℓ id id (sphericalLocationMeasure (E := E) f) id θ := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  set KZ := compositeTiltingNormConst E ω f ℓ
  have hK := compositeTiltingNormConst_pos hω hf hinv_norm_sq hℓ
  set fZ := compositeTiltedDensity ω f ℓ KZ
  have hfZ := isSphericalLocationDensity_compositeTiltedDensity hω hf hinv_norm_sq hℓ
  have hinvZ_0 : Integrable (fun z : E ↦ (‖z‖ ^ 2)⁻¹) (sphericalLocationMeasure fZ (0 : E)) :=
    integrable_inv_norm_sq_of_compositeCutoff_pos (ha_pos.trans ha_lt)
  have hbd := compositeBalancedRisk_baranchik_sub_id_bound hd hω hf hnorm_sq hinv_norm_sq hℓ hs
    ha_pos hinvZ_0 θ
  have h1ω_pos : 0 < 1 - ω := sub_pos.mpr hω.2
  have hIZ_pos : 0 < ∫ z : E, (‖z‖ ^ 2)⁻¹ ∂sphericalLocationMeasure fZ (0 : E) :=
    integral_inv_norm_sq_sphericalLocationMeasure_pos hfZ hinvZ_0
  have hfactor_neg : a * (∫ z : E, (‖z‖ ^ 2)⁻¹ ∂sphericalLocationMeasure fZ (0 : E)) -
      2 * (((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ)) < 0 := by
    rw [compositeCutoff_def] at ha_lt
    linarith [(lt_div_iff₀ hIZ_pos).mp ha_lt]
  have hinvZ_θ := integrable_inv_norm_sq_sphericalLocationMeasure hd hfZ hinvZ_0 θ
  obtain ⟨_, hrH_pos⟩ := integrable_and_pos_radial_sq_mul_sphereAvg hd hfZ hs θ hinvZ_θ
  have hpre_pos : 0 < a * KZ * (1 - ω) ^ 2 * ∫ r : ℝ, r ^ 2 * ∫ u : sphere (0 : E) 1,
      radialShrinkageKernel s (θ + r • (u : E)) ∂TauCeti.Probability.uniformSphereMeasure E
      ∂radialMeasure E fZ :=
    mul_pos (mul_pos (mul_pos ha_pos hK) (sq_pos_of_pos h1ω_pos)) hrH_pos
  exact sub_neg.mp (lt_of_le_of_lt hbd (mul_neg_of_pos_of_neg hpre_pos hfactor_neg))

/-- **Theorem 3.1 (``, `DominatesUnder` Bochner cutoff form)**. -/
theorem dominatesUnder_compositeBalancedRisk_baranchik_id (hd : 4 ≤ Module.finrank ℝ E)
    {ω : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1) {f ℓ s : ℝ → ℝ} (hf : IsSphericalLocationDensity f E)
    (hnorm_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) (sphericalLocationMeasure f (0 : E)))
    (hinv_norm_sq : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (sphericalLocationMeasure f (0 : E)))
    (hℓ : IsCompositeLossFn ℓ) (hs : IsBaranchikWeight s) {a : ℝ} (ha_pos : 0 < a)
    (ha_lt : a < compositeCutoff ω f ℓ E) :
    DominatesUnder (compositeBalancedRisk ω ℓ id id (sphericalLocationMeasure (E := E) f))
      (baranchikEstimator ω a s) id :=
  ⟨fun θ ↦ (compositeBalancedRisk_baranchik_lt_id hd hω hf hnorm_sq hinv_norm_sq hℓ hs ha_pos
      ha_lt θ).le,
    ⟨0, compositeBalancedRisk_baranchik_lt_id hd hω hf hnorm_sq hinv_norm_sq hℓ hs ha_pos
      ha_lt 0⟩⟩

/-- **Theorem 3.1 (``, `ℝ≥0∞` cutoff form)**: if `0 < a` and
`ENNReal.ofReal a * ∫⁻ z, ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ∂Z₀ < ENNReal.ofReal (2 * ((d - 2) / d))`,
then `baranchikEstimator ω a s` strictly dominates `id`. -/
theorem dominatesUnder_compositeBalancedRisk_baranchik_id_of_lintegral
    (hd : 4 ≤ Module.finrank ℝ E) {ω : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1) {f ℓ s : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E)
    (hnorm_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) (sphericalLocationMeasure f (0 : E)))
    (hinv_norm_sq : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (sphericalLocationMeasure f (0 : E)))
    (hℓ : IsCompositeLossFn ℓ) (hs : IsBaranchikWeight s) {a : ℝ} (ha_pos : 0 < a)
    (ha_enn : ENNReal.ofReal a * (∫⁻ z : E, ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ∂sphericalLocationMeasure
        (compositeTiltedDensity ω f ℓ (compositeTiltingNormConst E ω f ℓ)) (0 : E)) <
      ENNReal.ofReal (2 * (((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ)))) :
    DominatesUnder (compositeBalancedRisk ω ℓ id id (sphericalLocationMeasure (E := E) f))
      (baranchikEstimator ω a s) id := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  set KZ := compositeTiltingNormConst E ω f ℓ
  set fZ := compositeTiltedDensity ω f ℓ KZ
  have hfZ := isSphericalLocationDensity_compositeTiltedDensity hω hf hinv_norm_sq hℓ
  have hlint_lt : (∫⁻ z : E, ENNReal.ofReal ((‖z‖ ^ 2)⁻¹) ∂sphericalLocationMeasure fZ (0 : E)) <
      ⊤ := by
    by_contra htop
    rw [not_lt_top_iff] at htop
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr ha_pos).ne'] at ha_enn
    exact not_top_lt (ha_enn.trans ENNReal.ofReal_lt_top)
  have hinvZ_0 : Integrable (fun z : E ↦ (‖z‖ ^ 2)⁻¹) (sphericalLocationMeasure fZ (0 : E)) := by
    refine ⟨(by fun_prop : Measurable fun z : E ↦ (‖z‖ ^ 2)⁻¹).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _ ↦ inv_nonneg.mpr (sq_nonneg _))]
    exact hlint_lt
  have hIZ_pos : 0 < ∫ z : E, (‖z‖ ^ 2)⁻¹ ∂sphericalLocationMeasure fZ (0 : E) :=
    integral_inv_norm_sq_sphericalLocationMeasure_pos hfZ hinvZ_0
  have ha_lt : a < compositeCutoff ω f ℓ E := by
    rw [← ofReal_integral_eq_lintegral_ofReal hinvZ_0
        (ae_of_all _ fun _ ↦ inv_nonneg.mpr (sq_nonneg _)),
      ← ENNReal.ofReal_mul ha_pos.le, ENNReal.ofReal_lt_ofReal_iff_of_nonneg
        (mul_nonneg ha_pos.le (integral_nonneg fun _ ↦ inv_nonneg.mpr (sq_nonneg _)))] at ha_enn
    rw [compositeCutoff_def]
    exact (lt_div_iff₀ hIZ_pos).mpr ha_enn
  exact dominatesUnder_compositeBalancedRisk_baranchik_id hd hω hf hnorm_sq hinv_norm_sq hℓ hs
    ha_pos ha_lt

/-- Boundary weak dominance (`0 < a ≤ compositeCutoff ω f ℓ E`) for Theorem 3.1. -/
theorem weaklyDominatesUnder_compositeBalancedRisk_baranchik_id (hd : 4 ≤ Module.finrank ℝ E)
    {ω : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1) {f ℓ s : ℝ → ℝ} (hf : IsSphericalLocationDensity f E)
    (hnorm_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) (sphericalLocationMeasure f (0 : E)))
    (hinv_norm_sq : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (sphericalLocationMeasure f (0 : E)))
    (hℓ : IsCompositeLossFn ℓ) (hs : IsBaranchikWeight s) {a : ℝ} (ha_pos : 0 < a)
    (ha_le : a ≤ compositeCutoff ω f ℓ E) :
    WeaklyDominatesUnder (compositeBalancedRisk ω ℓ id id (sphericalLocationMeasure (E := E) f))
      (baranchikEstimator ω a s) id := by
  intro θ
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  set KZ := compositeTiltingNormConst E ω f ℓ
  have hK := compositeTiltingNormConst_pos hω hf hinv_norm_sq hℓ
  set fZ := compositeTiltedDensity ω f ℓ KZ
  have hfZ := isSphericalLocationDensity_compositeTiltedDensity hω hf hinv_norm_sq hℓ
  have hinvZ_0 : Integrable (fun z : E ↦ (‖z‖ ^ 2)⁻¹) (sphericalLocationMeasure fZ (0 : E)) :=
    integrable_inv_norm_sq_of_compositeCutoff_pos (ha_pos.trans_le ha_le)
  have hbd := compositeBalancedRisk_baranchik_sub_id_bound hd hω hf hnorm_sq hinv_norm_sq hℓ hs
    ha_pos hinvZ_0 θ
  have hIZ_pos : 0 < ∫ z : E, (‖z‖ ^ 2)⁻¹ ∂sphericalLocationMeasure fZ (0 : E) :=
    integral_inv_norm_sq_sphericalLocationMeasure_pos hfZ hinvZ_0
  have hfactor_nonpos : a * (∫ z : E, (‖z‖ ^ 2)⁻¹ ∂sphericalLocationMeasure fZ (0 : E)) -
      2 * (((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ)) ≤ 0 := by
    rw [compositeCutoff_def] at ha_le
    linarith [(le_div_iff₀ hIZ_pos).mp ha_le]
  have hinvZ_θ := integrable_inv_norm_sq_sphericalLocationMeasure hd hfZ hinvZ_0 θ
  obtain ⟨_, hrH_pos⟩ := integrable_and_pos_radial_sq_mul_sphereAvg hd hfZ hs θ hinvZ_θ
  have hpre_nn : 0 ≤ a * KZ * (1 - ω) ^ 2 * ∫ r : ℝ, r ^ 2 * ∫ u : sphere (0 : E) 1,
      radialShrinkageKernel s (θ + r • (u : E)) ∂TauCeti.Probability.uniformSphereMeasure E
      ∂radialMeasure E fZ :=
    mul_nonneg (mul_nonneg (mul_nonneg ha_pos.le hK.le) (sq_nonneg _)) hrH_pos.le
  exact sub_nonpos.mp (hbd.trans (mul_nonpos_of_nonneg_of_nonpos hpre_nn hfactor_nonpos))

end CompositeDominance

/-! ### 4. Power Losses $L^{q/2}$ (``) and Simultaneous Dominance -/

section SimultaneousLq

/-- Every power loss $\ell(t) = t^q$ with $q \in (0, 1]$ satisfies Condition **C3**
(`IsCompositeLossFn`). -/
theorem isCompositeLossFn_rpow {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) :
    IsCompositeLossFn (fun t : ℝ ↦ t ^ q) := by
  refine ⟨Real.zero_rpow hq0.ne', ?_, ?_, ?_, ?_⟩
  · exact (Real.continuous_rpow_const hq0.le).continuousOn
  · intro t ht
    exact (Real.contDiffAt_rpow_const_of_ne ht.ne').contDiffWithinAt
  · intro t ht
    rw [Real.deriv_rpow_const]
    exact mul_pos hq0 (Real.rpow_pos_of_pos ht _)
  · exact Real.concaveOn_rpow hq0.le hq1

/-- Simultaneous $L^{q/2}$ cutoff (``, equation `(15)` of Section 3.2):
$$a_0(q) = \frac{2(d - 2)}{d} \frac{\mathbb{E}_0[(\|X\|^2)^{q - 1}]}
{\mathbb{E}_0[(\|X\|^2)^{q - 2}]}.$$ -/
def compositeCutoffLq (f : ℝ → ℝ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (q : ℝ) : ℝ :=
  2 * (((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ)) *
    (∫ x : E, (‖x‖ ^ 2) ^ (q - 1) ∂sphericalLocationMeasure f (0 : E)) /
    (∫ x : E, (‖x‖ ^ 2) ^ (q - 2) ∂sphericalLocationMeasure f (0 : E))

/-- Definitional unfolding of `Papers.arxiv_2102_13083.compositeCutoffLq`. -/
lemma compositeCutoffLq_def (f : ℝ → ℝ) (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (q : ℝ) :
    compositeCutoffLq f E q =
      2 * (((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ)) *
        (∫ x : E, (‖x‖ ^ 2) ^ (q - 1) ∂sphericalLocationMeasure f (0 : E)) /
        (∫ x : E, (‖x‖ ^ 2) ^ (q - 2) ∂sphericalLocationMeasure f (0 : E)) := rfl

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Integrability of `(‖x‖ ^ 2) ^ (q - 2)` and `(‖x‖ ^ 2) ^ (q - 1)` for all `q ∈ [q₀, 1]` from
integrability of `(‖x‖ ^ 2)⁻¹` and `(‖x‖ ^ 2) ^ (q₀ - 2)` at `0`. -/
theorem integrable_rpow_norm_sq_of_Icc [Nontrivial E] {q₀ q : ℝ} (_hq₀_pos : 0 < q₀)
    (hq : q ∈ Set.Icc q₀ 1) {f : ℝ → ℝ} (hf : IsSphericalLocationDensity f E)
    (hinv0 : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (sphericalLocationMeasure f (0 : E)))
    (hq₀_int : Integrable (fun x : E ↦ (‖x‖ ^ 2) ^ (q₀ - 2))
      (sphericalLocationMeasure f (0 : E))) :
    Integrable (fun x : E ↦ (‖x‖ ^ 2) ^ (q - 2)) (sphericalLocationMeasure f (0 : E)) ∧
      Integrable (fun x : E ↦ (‖x‖ ^ 2) ^ (q - 1)) (sphericalLocationMeasure f (0 : E)) := by
  have : IsProbabilityMeasure (sphericalLocationMeasure f (0 : E)) := hf.isProbabilityMeasure_zero
  have hint2 : Integrable (fun x : E ↦ (‖x‖ ^ 2) ^ (q - 2))
      (sphericalLocationMeasure f (0 : E)) := by
    refine (hq₀_int.add hinv0).mono'
      (by fun_prop : Measurable fun x : E ↦ (‖x‖ ^ 2) ^ (q - 2)).aestronglyMeasurable ?_
    filter_upwards [ae_ne_zero_sphericalLocationMeasure f (0 : E)] with x hx
    have hsq : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hsq.le _)]
    rcases le_or_gt (‖x‖ ^ 2) 1 with hle1 | hgt1
    · have hp : q₀ - 2 ≤ q - 2 := by linarith [hq.1]
      have hrp := Real.rpow_le_rpow_of_exponent_ge hsq hle1 hp
      exact le_add_of_le_of_nonneg hrp (inv_nonneg.mpr (sq_nonneg _))
    · have hp : q - 2 ≤ -1 := by linarith [hq.2]
      have hrp := (Real.rpow_le_rpow_of_exponent_le hgt1.le hp).trans_eq (Real.rpow_neg_one _)
      exact le_add_of_nonneg_of_le (Real.rpow_nonneg hsq.le _) hrp
  have hint1 : Integrable (fun x : E ↦ (‖x‖ ^ 2) ^ (q - 1))
      (sphericalLocationMeasure f (0 : E)) := by
    refine (hq₀_int.add (integrable_const (1 : ℝ))).mono'
      (by fun_prop : Measurable fun x : E ↦ (‖x‖ ^ 2) ^ (q - 1)).aestronglyMeasurable ?_
    filter_upwards [ae_ne_zero_sphericalLocationMeasure f (0 : E)] with x hx
    have hsq : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hsq.le _)]
    rcases le_or_gt (‖x‖ ^ 2) 1 with hle1 | hgt1
    · have hp : q₀ - 2 ≤ q - 1 := by linarith [hq.1]
      exact le_add_of_le_of_nonneg (Real.rpow_le_rpow_of_exponent_ge hsq hle1 hp) zero_le_one
    · have hp : q - 1 ≤ 0 := by linarith [hq.2]
      have hrp := (Real.rpow_le_rpow_of_exponent_le hgt1.le hp).trans_eq (Real.rpow_zero _)
      exact le_add_of_nonneg_of_le (Real.rpow_nonneg hsq.le _) hrp
  exact ⟨hint2, hint1⟩

/-- For power loss $\ell(t) = t^q$ ($0 < q \le 1$), `compositeCutoff` is independent of $\omega$ and
equals `compositeCutoffLq f E q` (``). -/
theorem compositeCutoff_rpow_eq_compositeCutoffLq [Nontrivial E] {ω q : ℝ}
    (hω : ω ∈ Set.Ico (0 : ℝ) 1) (hq0 : 0 < q) (hq1 : q ≤ 1) {f : ℝ → ℝ}
    (hf : IsSphericalLocationDensity f E)
    (hinv0 : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (sphericalLocationMeasure f (0 : E))) :
    compositeCutoff ω f (fun t : ℝ ↦ t ^ q) E = compositeCutoffLq f E q := by
  have hℓ := isCompositeLossFn_rpow hq0 hq1
  have h1ω : 0 < 1 - ω := sub_pos.mpr hω.2
  set c := q * (1 - ω) ^ (q - 1)
  have hc_pos : 0 < c := mul_pos hq0 (Real.rpow_pos_of_pos h1ω _)
  rw [compositeCutoff_eq_ratio hω hf hinv0 hℓ, compositeCutoffLq_def]
  have hae_num : (∫ x : E, (Set.Ioi (0 : ℝ)).indicator (deriv fun t : ℝ ↦ t ^ q)
        ((1 - ω) * ‖x‖ ^ 2) ∂sphericalLocationMeasure f (0 : E)) =
      c * ∫ x : E, (‖x‖ ^ 2) ^ (q - 1) ∂sphericalLocationMeasure f (0 : E) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero_sphericalLocationMeasure f (0 : E)] with x hx
    have hsq : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    have hpos : 0 < (1 - ω) * ‖x‖ ^ 2 := mul_pos h1ω hsq
    rw [Set.indicator_of_mem hpos, Real.deriv_rpow_const, Real.mul_rpow h1ω.le hsq.le]
    dsimp only [c]; ring
  have hae_den : (∫ x : E, (Set.Ioi (0 : ℝ)).indicator (deriv fun t : ℝ ↦ t ^ q)
        ((1 - ω) * ‖x‖ ^ 2) / ‖x‖ ^ 2 ∂sphericalLocationMeasure f (0 : E)) =
      c * ∫ x : E, (‖x‖ ^ 2) ^ (q - 2) ∂sphericalLocationMeasure f (0 : E) := by
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero_sphericalLocationMeasure f (0 : E)] with x hx
    have hsq : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx)
    have hpos : 0 < (1 - ω) * ‖x‖ ^ 2 := mul_pos h1ω hsq
    have hrp : (‖x‖ ^ 2) ^ (q - 1) / ‖x‖ ^ 2 = (‖x‖ ^ 2) ^ (q - 2) := by
      rw [← Real.rpow_sub_one hsq.ne']; congr 1; ring
    rw [Set.indicator_of_mem hpos, Real.deriv_rpow_const, Real.mul_rpow h1ω.le hsq.le,
      mul_div_assoc, ← hrp]
    dsimp only [c]; ring
  rw [hae_num, hae_den]
  set Idem := ∫ x : E, (‖x‖ ^ 2) ^ (q - 2) ∂sphericalLocationMeasure f (0 : E)
  by_cases hIdem : Idem = 0
  · simp [hIdem]
  · field_simp [hc_pos.ne', hIdem]

/-- **Monotonicity of $a_0(q)$ on $[q_0, 1]$**: for `2 ≤ Module.finrank ℝ E` and `0 < q₀ ≤ 1`,
if $\mathbb{E}_0[\|X\|^{-2}] < \infty$ and $\mathbb{E}_0[(\|X\|^2)^{q_0 - 2}] < \infty$, then
$q \mapsto \mathrm{compositeCutoffLq}\ f\ E\ q$ is monotone nondecreasing on $[q_0, 1]$. -/
theorem monotoneOn_compositeCutoffLq (hd : 2 ≤ Module.finrank ℝ E) {q₀ : ℝ} (hq₀ : 0 < q₀)
    {f : ℝ → ℝ} (hf : IsSphericalLocationDensity f E)
    (hinv0 : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (sphericalLocationMeasure f (0 : E)))
    (hq₀_int : Integrable (fun x : E ↦ (‖x‖ ^ 2) ^ (q₀ - 2)) (sphericalLocationMeasure f (0 : E))) :
    MonotoneOn (compositeCutoffLq f E) (Set.Icc q₀ 1) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have : IsProbabilityMeasure (sphericalLocationMeasure f (0 : E)) := hf.isProbabilityMeasure_zero
  intro q₁ hq₁ q₂ hq₂ hq₁₂
  rcases eq_or_lt_of_le hq₁₂ with rfl | _hqlt
  · exact le_rfl
  obtain ⟨hint₁2, hint₁1⟩ := integrable_rpow_norm_sq_of_Icc hq₀ hq₁ hf hinv0 hq₀_int
  obtain ⟨hint₂2, hint₂1⟩ := integrable_rpow_norm_sq_of_Icc hq₀ hq₂ hf hinv0 hq₀_int
  have hpos_int : ∀ {p : ℝ}, Integrable (fun x : E ↦ (‖x‖ ^ 2) ^ p)
      (sphericalLocationMeasure f (0 : E)) →
      0 < ∫ x : E, (‖x‖ ^ 2) ^ p ∂sphericalLocationMeasure f (0 : E) := fun {p} hp ↦ by
    refine (integral_pos_iff_support_of_nonneg_ae
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (sq_nonneg _) _) hp).mpr ?_
    have hae : ∀ᵐ x ∂sphericalLocationMeasure f (0 : E),
        x ∈ Function.support (fun y : E ↦ (‖y‖ ^ 2) ^ p) := by
      filter_upwards [ae_ne_zero_sphericalLocationMeasure f (0 : E)] with x hx
      exact (Real.rpow_pos_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hx)) _).ne'
    have h1 : sphericalLocationMeasure f (0 : E)
        (Function.support (fun y : E ↦ (‖y‖ ^ 2) ^ p)) = 1 := by
      rw [← measure_univ (μ := sphericalLocationMeasure f (0 : E))]
      exact measure_congr (eventuallyEqSet_univ.mpr hae)
    rw [h1]; exact zero_lt_one
  set D₁ := ∫ x : E, (‖x‖ ^ 2) ^ (q₁ - 2) ∂sphericalLocationMeasure f (0 : E)
  set D₂ := ∫ x : E, (‖x‖ ^ 2) ^ (q₂ - 2) ∂sphericalLocationMeasure f (0 : E)
  have hD₁ : 0 < D₁ := hpos_int hint₁2
  have hD₂ : 0 < D₂ := hpos_int hint₂2
  let P₀ := sphericalLocationMeasure f (0 : E)
  let w : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal ((‖x‖ ^ 2) ^ (q₁ - 2) / D₁)
  let μ₁ : Measure E := P₀.withDensity w
  have hw_meas : Measurable (fun x : E ↦ (‖x‖ ^ 2) ^ (q₁ - 2) / D₁) := by fun_prop
  have hw_nn : ∀ x : E, 0 ≤ (‖x‖ ^ 2) ^ (q₁ - 2) / D₁ :=
    fun x ↦ div_nonneg (Real.rpow_nonneg (sq_nonneg _) _) hD₁.le
  have hμ₁_prob : IsProbabilityMeasure μ₁ := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hint₁2.div_const D₁) (ae_of_all _ hw_nn),
      integral_div, div_self hD₁.ne', ENNReal.ofReal_one]
  have h_to_P₀ : ∀ {φ : E → ℝ}, Integrable (fun x : E ↦ ((‖x‖ ^ 2) ^ (q₁ - 2) / D₁) * φ x) P₀ →
      Integrable φ μ₁ ∧ ∫ x : E, φ x ∂μ₁ =
        (∫ x : E, (‖x‖ ^ 2) ^ (q₁ - 2) * φ x ∂P₀) / D₁ := by
    intro φ hφ
    have hm : Integrable φ μ₁ := (TauCeti.Probability.integrable_withDensity_ofReal_iff
      hw_meas.aemeasurable (ae_of_all _ hw_nn)).mpr (by simpa [smul_eq_mul] using hφ)
    have hint_eq : ∫ x : E, φ x ∂μ₁ = ∫ x : E, ((‖x‖ ^ 2) ^ (q₁ - 2) / D₁) * φ x ∂P₀ := by
      simpa [smul_eq_mul] using TauCeti.Probability.integral_withDensity_ofReal
        hw_meas.aemeasurable (ae_of_all _ hw_nn) φ (μ := P₀)
    have hint_eq2 : (∫ x : E, ((‖x‖ ^ 2) ^ (q₁ - 2) / D₁) * φ x ∂P₀) =
        (∫ x : E, (‖x‖ ^ 2) ^ (q₁ - 2) * φ x ∂P₀) / D₁ := by
      simp_rw [div_mul_eq_mul_div, integral_div]
    exact ⟨hm, hint_eq.trans hint_eq2⟩
  have h_g_int : Integrable (fun x : E ↦ ((‖x‖ ^ 2) ^ (q₁ - 2) / D₁) * (‖x‖ ^ 2)) P₀ := by
    refine (hint₁1.div_const D₁).congr ?_
    filter_upwards [ae_ne_zero_sphericalLocationMeasure f (0 : E)] with x hx
    have hsq := sq_pos_of_pos (norm_pos_iff.mpr hx)
    rw [div_mul_eq_mul_div, ← Real.rpow_add_one hsq.ne', show q₁ - 2 + 1 = q₁ - 1 by ring]
  have h_h_int :
      Integrable (fun x : E ↦ ((‖x‖ ^ 2) ^ (q₁ - 2) / D₁) * (‖x‖ ^ 2) ^ (q₂ - q₁)) P₀ := by
    refine (hint₂2.div_const D₁).congr ?_
    filter_upwards [ae_ne_zero_sphericalLocationMeasure f (0 : E)] with x hx
    have hsq := sq_pos_of_pos (norm_pos_iff.mpr hx)
    rw [div_mul_eq_mul_div, ← Real.rpow_add hsq, show q₁ - 2 + (q₂ - q₁) = q₂ - 2 by ring]
  have h_gh_int : Integrable (fun x : E ↦ ((‖x‖ ^ 2) ^ (q₁ - 2) / D₁) *
      (‖x‖ ^ 2 * (‖x‖ ^ 2) ^ (q₂ - q₁))) P₀ := by
    refine (hint₂1.div_const D₁).congr ?_
    filter_upwards [ae_ne_zero_sphericalLocationMeasure f (0 : E)] with x hx
    have hsq := sq_pos_of_pos (norm_pos_iff.mpr hx)
    rw [div_mul_eq_mul_div, ← mul_assoc, ← Real.rpow_add_one hsq.ne', ← Real.rpow_add hsq,
      show q₁ - 2 + 1 + (q₂ - q₁) = q₂ - 1 by ring]
  obtain ⟨hg_μ, hg_eq⟩ := h_to_P₀ h_g_int
  obtain ⟨hh_μ, hh_eq⟩ := h_to_P₀ h_h_int
  obtain ⟨hgh_μ, hgh_eq⟩ := h_to_P₀ h_gh_int
  have hae_pos_μ : ∀ᵐ x : E ∂μ₁, ‖x‖ ^ 2 ∈ Set.Ioi (0 : ℝ) := by
    have h0 : P₀ {x : E | ¬ ‖x‖ ^ 2 ∈ Set.Ioi (0 : ℝ)} = 0 := by
      have hae0 := ae_ne_zero_sphericalLocationMeasure f (0 : E)
      rw [ae_iff] at hae0
      convert hae0 using 2; ext x; simp
    exact ae_iff.mpr (withDensity_absolutelyContinuous P₀ w h0)
  have hg_mono : MonotoneOn (id : ℝ → ℝ) (Set.Ioi 0) := monotoneOn_id
  have hh_mono : MonotoneOn (fun t : ℝ ↦ t ^ (q₂ - q₁)) (Set.Ioi 0) := fun t₁ ht₁ t₂ _ht₂ ht ↦
    Real.rpow_le_rpow (mem_Ioi.mp ht₁).le ht (sub_nonneg.mpr hq₁₂)
  have hcov := integral_mul_ge_integral_mul_integral_of_monotoneOn (Y := fun x : E ↦ ‖x‖ ^ 2)
    hae_pos_μ hg_mono hh_mono hg_μ hh_μ hgh_μ
  simp only [id_eq] at hcov
  rw [hg_eq, hh_eq, hgh_eq] at hcov
  have hnum1 : (∫ x : E, (‖x‖ ^ 2) ^ (q₁ - 2) * ‖x‖ ^ 2 ∂P₀) =
      ∫ x : E, (‖x‖ ^ 2) ^ (q₁ - 1) ∂P₀ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero_sphericalLocationMeasure f (0 : E)] with x hx
    rw [← Real.rpow_add_one (sq_pos_of_pos (norm_pos_iff.mpr hx)).ne']
    ring_nf
  have hden2 : (∫ x : E, (‖x‖ ^ 2) ^ (q₁ - 2) * (‖x‖ ^ 2) ^ (q₂ - q₁) ∂P₀) = D₂ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero_sphericalLocationMeasure f (0 : E)] with x hx
    rw [← Real.rpow_add (sq_pos_of_pos (norm_pos_iff.mpr hx)),
      show q₁ - 2 + (q₂ - q₁) = q₂ - 2 by ring]
  have hnum2 : (∫ x : E, (‖x‖ ^ 2) ^ (q₁ - 2) * (‖x‖ ^ 2 * (‖x‖ ^ 2) ^ (q₂ - q₁)) ∂P₀) =
      ∫ x : E, (‖x‖ ^ 2) ^ (q₂ - 1) ∂P₀ := by
    refine integral_congr_ae ?_
    filter_upwards [ae_ne_zero_sphericalLocationMeasure f (0 : E)] with x hx
    have hsq := sq_pos_of_pos (norm_pos_iff.mpr hx)
    rw [← mul_assoc, ← Real.rpow_add_one hsq.ne', ← Real.rpow_add hsq,
      show q₁ - 2 + 1 + (q₂ - q₁) = q₂ - 1 by ring]
  rw [hnum1, hden2, hnum2] at hcov
  have hratio : (∫ x : E, (‖x‖ ^ 2) ^ (q₁ - 1) ∂P₀) / D₁ ≤
      (∫ x : E, (‖x‖ ^ 2) ^ (q₂ - 1) ∂P₀) / D₂ := by
    rw [div_le_div_iff₀ hD₁ hD₂]
    have hm := mul_le_mul_of_nonneg_right hcov (sq_pos_of_pos hD₁).le
    calc (∫ x : E, (‖x‖ ^ 2) ^ (q₁ - 1) ∂P₀) * D₂
        = ((∫ x : E, (‖x‖ ^ 2) ^ (q₁ - 1) ∂P₀) / D₁ * (D₂ / D₁)) * D₁ ^ 2 := by
          field_simp [hD₁.ne']
      _ ≤ ((∫ x : E, (‖x‖ ^ 2) ^ (q₂ - 1) ∂P₀) / D₁) * D₁ ^ 2 := hm
      _ = (∫ x : E, (‖x‖ ^ 2) ^ (q₂ - 1) ∂P₀) * D₁ := by field_simp [hD₁.ne']
  rw [compositeCutoffLq_def, compositeCutoffLq_def]
  change 2 * (((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ)) *
      (∫ x : E, (‖x‖ ^ 2) ^ (q₁ - 1) ∂P₀) / D₁ ≤
    2 * (((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ)) *
      (∫ x : E, (‖x‖ ^ 2) ^ (q₂ - 1) ∂P₀) / D₂
  have hd_nn : 0 ≤ 2 * (((Module.finrank ℝ E : ℝ) - 2) / (Module.finrank ℝ E : ℝ)) := by
    have hd2 : (2 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hd
    have hd_sub : (0 : ℝ) ≤ (Module.finrank ℝ E : ℝ) - 2 := by linarith
    positivity
  simpa only [mul_div_assoc] using mul_le_mul_of_nonneg_left hratio hd_nn

private lemma integrable_rpow_sub_two_of_compositeCutoffLq_pos {f : ℝ → ℝ} {q₀ : ℝ}
    (hcut : 0 < compositeCutoffLq f E q₀) :
    Integrable (fun x : E ↦ (‖x‖ ^ 2) ^ (q₀ - 2)) (sphericalLocationMeasure f (0 : E)) := by
  by_contra hnot
  rw [compositeCutoffLq_def, integral_undef hnot, div_zero] at hcut
  exact lt_irrefl 0 hcut

/-- **Simultaneous $L^{q/2}$ dominance (`manuscrit.tex` lines 456–457)**: for `dim_ℝ E ≥ 4`,
`ω ∈ [0, 1)`, `0 < q₀ ≤ 1`, and finite $\mathbb{E}_0[\|X\|^2]$ and $\mathbb{E}_0[\|X\|^{-2}]$,
a Baranchik estimator `baranchikEstimator ω a s` with `0 < a < compositeCutoffLq f E q₀`
simultaneously dominates `id` for all power losses $\ell(t) = t^q$ with $q \in [q_0, 1]$. -/
theorem simultaneous_dominatesUnder_compositeBalancedRisk_rpow
    (hd : 4 ≤ Module.finrank ℝ E) {ω q₀ : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1) (hq₀ : 0 < q₀)
    (hq₀1 : q₀ ≤ 1) {f s : ℝ → ℝ} (hf : IsSphericalLocationDensity f E)
    (hnorm_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) (sphericalLocationMeasure f (0 : E)))
    (hinv_norm_sq : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (sphericalLocationMeasure f (0 : E)))
    (hs : IsBaranchikWeight s) {a : ℝ} (ha_pos : 0 < a) (ha_lt : a < compositeCutoffLq f E q₀) :
    ∀ q ∈ Set.Icc q₀ 1,
      DominatesUnder
        (compositeBalancedRisk ω (fun t : ℝ ↦ t ^ q) id id (sphericalLocationMeasure (E := E) f))
        (baranchikEstimator ω a s) id := by
  intro q hq
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have hq_pos : 0 < q := lt_of_lt_of_le hq₀ hq.1
  have hℓ := isCompositeLossFn_rpow hq_pos hq.2
  have hq₀_int := integrable_rpow_sub_two_of_compositeCutoffLq_pos (ha_pos.trans ha_lt)
  have hmono := monotoneOn_compositeCutoffLq (by omega) hq₀ hf hinv_norm_sq hq₀_int
    (left_mem_Icc.mpr hq₀1) hq hq.1
  have ha_lt_q : a < compositeCutoff ω f (fun t : ℝ ↦ t ^ q) E := by
    rw [compositeCutoff_rpow_eq_compositeCutoffLq hω hq_pos hq.2 hf hinv_norm_sq]
    exact lt_of_lt_of_le ha_lt hmono
  exact dominatesUnder_compositeBalancedRisk_baranchik_id hd hω hf hnorm_sq hinv_norm_sq hℓ hs
    ha_pos ha_lt_q

/-- Boundary weak simultaneous $L^{q/2}$ dominance for `0 < a ≤ compositeCutoffLq f E q₀`
(`manuscrit.tex` line 457). -/
theorem simultaneous_weaklyDominatesUnder_compositeBalancedRisk_rpow
    (hd : 4 ≤ Module.finrank ℝ E) {ω q₀ : ℝ} (hω : ω ∈ Set.Ico (0 : ℝ) 1) (hq₀ : 0 < q₀)
    (hq₀1 : q₀ ≤ 1) {f s : ℝ → ℝ} (hf : IsSphericalLocationDensity f E)
    (hnorm_sq : Integrable (fun x : E ↦ ‖x‖ ^ 2) (sphericalLocationMeasure f (0 : E)))
    (hinv_norm_sq : Integrable (fun x : E ↦ (‖x‖ ^ 2)⁻¹) (sphericalLocationMeasure f (0 : E)))
    (hs : IsBaranchikWeight s) {a : ℝ} (ha_pos : 0 < a) (ha_le : a ≤ compositeCutoffLq f E q₀) :
    ∀ q ∈ Set.Icc q₀ 1,
      WeaklyDominatesUnder
        (compositeBalancedRisk ω (fun t : ℝ ↦ t ^ q) id id (sphericalLocationMeasure (E := E) f))
        (baranchikEstimator ω a s) id := by
  intro q hq
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have hq_pos : 0 < q := lt_of_lt_of_le hq₀ hq.1
  have hℓ := isCompositeLossFn_rpow hq_pos hq.2
  have hq₀_int := integrable_rpow_sub_two_of_compositeCutoffLq_pos (ha_pos.trans_le ha_le)
  have hmono := monotoneOn_compositeCutoffLq (by omega) hq₀ hf hinv_norm_sq hq₀_int
    (left_mem_Icc.mpr hq₀1) hq hq.1
  have ha_le_q : a ≤ compositeCutoff ω f (fun t : ℝ ↦ t ^ q) E := by
    rw [compositeCutoff_rpow_eq_compositeCutoffLq hω hq_pos hq.2 hf hinv_norm_sq]
    exact le_trans ha_le hmono
  exact weaklyDominatesUnder_compositeBalancedRisk_baranchik_id hd hω hf hnorm_sq hinv_norm_sq hℓ
    hs ha_pos ha_le_q

end

end SimultaneousLq

end Papers.arxiv_2102_13083
