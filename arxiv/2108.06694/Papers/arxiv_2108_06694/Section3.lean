module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Mania and R. Tevzadze, "Martingale
   Transformations of Brownian Motion with Application to Functional Equations",
   arXiv:2108.06694v1, https://arxiv.org/abs/2108.06694. Original paper copyright (c) 2021
   M. Mania and R. Tevzadze, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Probability.BrownianMotion.HermiteMartingale
public import Mathlib.Topology.Order.Cadlag
public import Papers.arxiv_2108_06694.QuadraticIntegrability

import PaperLib.Analysis.Real.CauchyFunctional
import Papers.arxiv_2108_06694.Section2
import TauCeti.Probability.BrownianMotion.ExponentialMartingale
import TauCeti.Probability.BrownianMotion.Martingale
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Section 3: Application to Functional Equations

This module formalizes the main martingale characterizations of functional equations in Section 3
of M. Mania and R. Tevzadze, *"Martingale Transformations of Brownian Motion with Application to
Functional Equations"* (`arXiv:2108.06694v1`), building upon the reflected Brownian conditioning
identities in `GaussianHeat`, the Gaussian integrability and forward martingale transforms in
`QuadraticIntegrability`, and the inverse PDE martingale classifications in `Section2`:

1. **Additive Cauchy martingale characterization
   (`additive_cauchy_martingale_tfae`,
   `measurable_and_add_eq_iff_martingale_and_ae_isRightContinuous`,
   `martingale_and_ae_isRightContinuous_zero_iff_exists_mul`)**:
   For a Brownian motion `W` relative to `ℱ` under `P` and `f : ℝ → ℝ`, Lebesgue measurability
   (`AEMeasurable f volume`) together with Cauchy's additive equation `f (x + y) = f x + f y` is
   equivalent to `f 0 = 0` and `t ↦ f (W t)` being an almost-surely right-continuous
   `ℱ`-martingale, and to `f x = b * x` for some `b : ℝ`.
2. **Quadratic functional equation martingale characterization
   (`isQuadraticEq_martingale_tfae`,
   `measurable_and_isQuadraticEq_iff_martingale_sub_integral`,
   `martingale_sub_integral_even_iff_exists_mul_sq`,
   `measurable_and_isQuadraticEq_iff_exists_mul_sq`)**:
   Equivalence between (i) Lebesgue measurable (`AEMeasurable f volume`) solutions of the quadratic
   functional equation `f (x + y) + f (x - y) = 2 * f x + 2 * f y`, (ii) Lebesgue measurable even
   functions with `f 0 = 0` such that `f (W t)` is integrable for every `t : ℝ≥0` and
   `f (W t) - E[f (W t)]` is an almost-surely right-continuous `ℱ`-martingale, and (iii) homogeneous
   quadratic monomials `f x = a * x ^ 2`, together with the resulting Brownian-motion proof
   classifying all Lebesgue measurable solutions of `Papers.arxiv_2108_06694.IsQuadraticEq`.
3. **Positive d'Alembert functional equation martingale characterization
   (`isDAlembert_pos_martingale_tfae`,
   `measurable_pos_and_isDAlembert_iff_martingale_div_integral`,
   `martingale_div_integral_even_iff_exists_cosh`,
   `measurable_pos_and_isDAlembert_iff_exists_cosh`,
   `measurable_pos_and_isDAlembert_iff_exists_half_exp_add_exp`)**:
   Equivalence between (i) Lebesgue measurable (`AEMeasurable f volume`) strictly positive solutions
   of d'Alembert's functional equation `f (x + y) + f (x - y) = 2 * f x * f y`, (ii) Lebesgue
   measurable strictly positive even functions with `f 0 = 1` such that `f (W t)` is integrable
   for every `t : ℝ≥0` and `f (W t) / E[f (W t)]` is an almost-surely right-continuous
   `ℱ`-martingale, and (iii) hyperbolic cosines
   `f x = Real.cosh (lam * x) = (1 / 2) * (Real.exp (lam * x) + Real.exp (-lam * x))`, together
   with the resulting Brownian-motion proof classifying all Lebesgue measurable strictly positive
   solutions of `Real.IsDAlembert`.
4. **Standard Wiener space witnesses**:
   Concrete non-vacuity witnesses on `ℕ → C(unitInterval, ℝ)` with `stdWienerInfinitePi`,
   `gluedWienerProcess`, and `gluedWienerNaturalFiltration` for `f x = 5 * x ^ 2`,
   `f x = Real.cosh (3 * x)`, and `f x = 4 * x`.

## Main declarations

* `Papers.arxiv_2108_06694.additive_cauchy_martingale_tfae`,
  `Papers.arxiv_2108_06694.measurable_and_add_eq_iff_martingale_and_ae_isRightContinuous`,
  `Papers.arxiv_2108_06694.martingale_and_ae_isRightContinuous_zero_iff_exists_mul`.
* `Papers.arxiv_2108_06694.isQuadraticEq_martingale_tfae`,
  `Papers.arxiv_2108_06694.measurable_and_isQuadraticEq_iff_martingale_sub_integral`,
  `Papers.arxiv_2108_06694.martingale_sub_integral_even_iff_exists_mul_sq`,
  `Papers.arxiv_2108_06694.measurable_and_isQuadraticEq_iff_exists_mul_sq`.
* `Papers.arxiv_2108_06694.isDAlembert_pos_martingale_tfae`,
  `Papers.arxiv_2108_06694.measurable_pos_and_isDAlembert_iff_martingale_div_integral`,
  `Papers.arxiv_2108_06694.martingale_div_integral_even_iff_exists_cosh`,
  `Papers.arxiv_2108_06694.measurable_pos_and_isDAlembert_iff_exists_cosh`,
  `Papers.arxiv_2108_06694.measurable_pos_and_isDAlembert_iff_exists_half_exp_add_exp`.
* `Papers.arxiv_2108_06694.isQuadraticEq_martingale_five_mul_sq_gluedWienerProcess`,
  `Papers.arxiv_2108_06694.isDAlembert_pos_martingale_cosh_three_mul_gluedWienerProcess`,
  `Papers.arxiv_2108_06694.exists_gluedWiener_functional_equation_martingale_witnesses`.

## Source correspondence

* `main.tex` (`arXiv:2108.06694v1`), Section 3:
  * Introductory additive Cauchy martingale characterization (lines 455–459):
    `additive_cauchy_martingale_tfae`,
    `measurable_and_add_eq_iff_martingale_and_ae_isRightContinuous`,
    `martingale_and_ae_isRightContinuous_zero_iff_exists_mul`.
  * Theorem 3 (Eqs. (21), (30), lines 565–634):
    `isQuadraticEq_martingale_tfae`,
    `measurable_and_isQuadraticEq_iff_martingale_sub_integral`,
    `martingale_sub_integral_even_iff_exists_mul_sq`,
    `measurable_and_isQuadraticEq_iff_exists_mul_sq`.
  * Theorem 4 (Eqs. (36)–(37), lines 652–730):
    `isDAlembert_pos_martingale_tfae`,
    `measurable_pos_and_isDAlembert_iff_martingale_div_integral`,
    `martingale_div_integral_even_iff_exists_cosh`,
    `measurable_pos_and_isDAlembert_iff_exists_cosh`,
    `measurable_pos_and_isDAlembert_iff_exists_half_exp_add_exp`.
  * Supporting Lemmas 1–2 and Remark 1 (Eqs. (22)–(23), (25)–(26))
    are formalized in `Papers.arxiv_2108_06694.GaussianHeat` and
    `Papers.arxiv_2108_06694.QuadraticIntegrability`.

## Formalization notes

* In Theorem 4, assertion `ii)` (`main.tex` line 656), Lebesgue measurability of `f` is a standing
  assumption carried over from the surrounding prose (line 650) and from Theorem 1 (`main.tex`
  line 222), which the proof of `ii) → iii)` invokes at line 721; we make `AEMeasurable f volume`
  explicit in assertion `ii)`, matching Theorem 3 `ii)` (line 570). Moreover, in the proof of
  `ii) → iii)` of Theorem 4 (`main.tex` lines 721–726), applying the repaired
  exponential-combination characterization `a + b ≠ 0` from `Section2` handles the constant case
  `\lambda = 0` (`f = 1`) as well as `\lambda \neq 0` (`a = b = 1 / 2`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_06694


section AdditiveCauchy

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- **Martingale characterization of measurable additive Cauchy functions**: for a Brownian motion
`W` relative to `ℱ` under `P` and `f : ℝ → ℝ`, the following three assertions are equivalent:
1. `f` is Lebesgue measurable (`AEMeasurable f volume`) and satisfies `f (x + y) = f x + f y` for
   all `x, y : ℝ`;
2. `f 0 = 0`, `t ↦ f (W t)` is an `ℱ`-martingale under `P`, and `t ↦ f (W t ω)` is right-continuous
   on `[0, ∞)` for `P`-almost every `ω`;
3. `f x = b * x` for all `x : ℝ` for some constant `b : ℝ`. -/
theorem additive_cauchy_martingale_tfae
    (hW : IsBrownianReal W P) (hWF : IsFilteredPreBrownianReal ℱ W P) (f : ℝ → ℝ) :
    List.TFAE [
      AEMeasurable f volume ∧ ∀ x y : ℝ, f (x + y) = f x + f y,
      f 0 = 0 ∧ Martingale (fun t ω ↦ f (W t ω)) ℱ P ∧
        ∀ᵐ ω ∂P, IsRightContinuous (fun t : ℝ≥0 ↦ f (W t ω)),
      ∃ b : ℝ, ∀ x : ℝ, f x = b * x] := by
  tfae_have 1 → 2 := by
    rintro ⟨hf, hadd⟩
    have hf0 : f 0 = 0 := by
      have h00 := hadd 0 0
      rw [add_zero] at h00
      linarith
    let φ : ℝ →+ ℝ :=
      { toFun := f
        map_zero' := hf0
        map_add' := hadd }
    have hlin : ∀ x : ℝ, f x = f 1 * x := Real.eq_mul_one_of_aemeasurable (f := φ) hf
    have hf_meas : Measurable f := by
      rw [show f = fun x ↦ f 1 * x from funext hlin]
      exact measurable_const.mul measurable_id
    have hM : Martingale (fun t ω ↦ f (W t ω)) ℱ P := by
      refine (hWF.martingale.smul (f 1)).congr
        (fun t ↦ (hf_meas.comp (hWF.adapted t)).stronglyMeasurable)
        fun t ↦ Eventually.of_forall fun ω ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, hlin (W t ω)]
    have hrc : ∀ᵐ ω ∂P, IsRightContinuous (fun t : ℝ≥0 ↦ f (W t ω)) := by
      filter_upwards [hW.cont] with ω hω
      have hfun : (fun t : ℝ≥0 ↦ f (W t ω)) = fun t : ℝ≥0 ↦ f 1 * W t ω :=
        funext fun t ↦ hlin (W t ω)
      rw [hfun]
      exact (continuous_const.mul hω).isRightContinuous
    exact ⟨hf0, hM, hrc⟩
  tfae_have 2 → 3 := by
    rintro ⟨hf0, hM, hrc⟩
    obtain ⟨b, c, hbc⟩ := eq_affine_of_martingale_and_ae_isRightContinuous hW hWF hM hrc
    have hc0 : c = 0 := by
      have h0 := hbc 0
      rw [hf0, mul_zero, zero_add] at h0
      exact h0.symm
    refine ⟨b, fun x ↦ ?_⟩
    rw [hbc x, hc0, add_zero]
  tfae_have 3 → 1 := by
    rintro ⟨b, hb⟩
    have hfun : f = fun x ↦ b * x := funext hb
    rw [hfun]
    exact ⟨(measurable_const.mul measurable_id).aemeasurable, fun x y ↦ by ring⟩
  tfae_finish

/-- Equivalence between Lebesgue measurable (`AEMeasurable f volume`) solutions of Cauchy's additive
functional equation `f (x + y) = f x + f y` and origin-vanishing almost-surely right-continuous
Brownian martingale transformations `t ↦ f (W t)`. -/
theorem measurable_and_add_eq_iff_martingale_and_ae_isRightContinuous
    (hW : IsBrownianReal W P) (hWF : IsFilteredPreBrownianReal ℱ W P) {f : ℝ → ℝ} :
    (AEMeasurable f volume ∧ ∀ x y : ℝ, f (x + y) = f x + f y) ↔
      (f 0 = 0 ∧ Martingale (fun t ω ↦ f (W t ω)) ℱ P ∧
        ∀ᵐ ω ∂P, IsRightContinuous (fun t : ℝ≥0 ↦ f (W t ω))) :=
  (additive_cauchy_martingale_tfae hW hWF f).out 1 2

/-- Equivalence between origin-vanishing almost-surely right-continuous Brownian martingale
transformations `t ↦ f (W t)` and homogeneous linear functions `f x = b * x`. -/
theorem martingale_and_ae_isRightContinuous_zero_iff_exists_mul
    (hW : IsBrownianReal W P) (hWF : IsFilteredPreBrownianReal ℱ W P) {f : ℝ → ℝ} :
    (f 0 = 0 ∧ Martingale (fun t ω ↦ f (W t ω)) ℱ P ∧
        ∀ᵐ ω ∂P, IsRightContinuous (fun t : ℝ≥0 ↦ f (W t ω))) ↔
      ∃ b : ℝ, ∀ x : ℝ, f x = b * x :=
  (additive_cauchy_martingale_tfae hW hWF f).out 2 3

end AdditiveCauchy

section QuadraticEquation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- **Martingale characterization of measurable solutions of the quadratic functional equation**:
for a Brownian motion `W` relative to `ℱ` under `P` and `f : ℝ → ℝ`, the following three assertions
are equivalent:
1. `f` is Lebesgue measurable (`AEMeasurable f volume`) and satisfies
   `Papers.arxiv_2108_06694.IsQuadraticEq f`
   (`f (x + y) + f (x - y) = 2 * f x + 2 * f y` for all `x, y : ℝ`);
2. `f` is Lebesgue measurable (`AEMeasurable f volume`) and even with `f 0 = 0`, `f (W t)` is
   `P`-integrable for every `t : ℝ≥0`, and `t ↦ f (W t) - E[f (W t)]` is a `P`-almost surely
   right-continuous `ℱ`-martingale;
3. `f x = a * x ^ 2` for all `x : ℝ` for some constant `a : ℝ`. -/
theorem isQuadraticEq_martingale_tfae
    (hW : IsBrownianReal W P) (hWF : IsFilteredPreBrownianReal ℱ W P) (f : ℝ → ℝ) :
    List.TFAE [
      AEMeasurable f volume ∧ IsQuadraticEq f,
      AEMeasurable f volume ∧ Function.Even f ∧ f 0 = 0 ∧
        (∀ t : ℝ≥0, Integrable (fun ω ↦ f (W t ω)) P) ∧
        Martingale (fun t ω ↦ f (W t ω) - ∫ ω', f (W t ω') ∂P) ℱ P ∧
        (∀ᵐ ω ∂P, IsRightContinuous (fun t : ℝ≥0 ↦ f (W t ω) - ∫ ω', f (W t ω') ∂P)),
      ∃ a : ℝ, ∀ x : ℝ, f x = a * x ^ 2] := by
  tfae_have 1 → 2 := by
    rintro ⟨hf, hq⟩
    obtain ⟨hf0, heven, _, hInt, hM, hcont⟩ :=
      martingale_and_continuous_of_isQuadraticEq hWF hW hf hq
    exact ⟨hf, heven, hf0, hInt, hM, hcont.mono fun _ hω ↦ hω.isRightContinuous⟩
  tfae_have 2 → 3 := by
    rintro ⟨hf, heven, hf0, hInt, hM, hrc⟩
    obtain ⟨a, b, c, hfeq⟩ :=
      (martingale_sub_integral_and_ae_isRightContinuous_iff hW hWF hf hInt).mp ⟨hM, hrc⟩
    have hc0 : c = 0 := by
      have h0 := hfeq 0
      rw [hf0] at h0
      linarith
    have hb0 : b = 0 := by
      have hev1 : f (-1) = f 1 := heven 1
      rw [hfeq (-1), hfeq 1] at hev1
      linarith
    refine ⟨a, fun x ↦ ?_⟩
    rw [hfeq x, hb0, hc0]
    ring
  tfae_have 3 → 1 := by
    rintro ⟨a, hfeq⟩
    have hfun : f = fun x ↦ a * x ^ 2 := funext hfeq
    rw [hfun]
    exact ⟨(measurable_const.mul (measurable_id.pow_const 2)).aemeasurable,
      isQuadraticEq_const_mul_sq a⟩
  tfae_finish

/-- Equivalence between Lebesgue measurable (`AEMeasurable f volume`) solutions of
`Papers.arxiv_2108_06694.IsQuadraticEq` and Lebesgue measurable even origin-vanishing functions
whose centered Brownian composition `t ↦ f (W t) - E[f (W t)]` is an integrable almost-surely
right-continuous `ℱ`-martingale. -/
theorem measurable_and_isQuadraticEq_iff_martingale_sub_integral
    (hW : IsBrownianReal W P) (hWF : IsFilteredPreBrownianReal ℱ W P) {f : ℝ → ℝ} :
    (AEMeasurable f volume ∧ IsQuadraticEq f) ↔
      (AEMeasurable f volume ∧ Function.Even f ∧ f 0 = 0 ∧
        (∀ t : ℝ≥0, Integrable (fun ω ↦ f (W t ω)) P) ∧
        Martingale (fun t ω ↦ f (W t ω) - ∫ ω', f (W t ω') ∂P) ℱ P ∧
        (∀ᵐ ω ∂P, IsRightContinuous (fun t : ℝ≥0 ↦ f (W t ω) - ∫ ω', f (W t ω') ∂P))) :=
  (isQuadraticEq_martingale_tfae hW hWF f).out 1 2

/-- Equivalence between Lebesgue measurable (`AEMeasurable f volume`) even origin-vanishing
functions whose centered Brownian composition `t ↦ f (W t) - E[f (W t)]` is an integrable
almost-surely right-continuous `ℱ`-martingale and homogeneous quadratic monomials `f x = a * x ^ 2`.
-/
theorem martingale_sub_integral_even_iff_exists_mul_sq
    (hW : IsBrownianReal W P) (hWF : IsFilteredPreBrownianReal ℱ W P) {f : ℝ → ℝ} :
    (AEMeasurable f volume ∧ Function.Even f ∧ f 0 = 0 ∧
        (∀ t : ℝ≥0, Integrable (fun ω ↦ f (W t ω)) P) ∧
        Martingale (fun t ω ↦ f (W t ω) - ∫ ω', f (W t ω') ∂P) ℱ P ∧
        (∀ᵐ ω ∂P, IsRightContinuous (fun t : ℝ≥0 ↦ f (W t ω) - ∫ ω', f (W t ω') ∂P))) ↔
      ∃ a : ℝ, ∀ x : ℝ, f x = a * x ^ 2 :=
  (isQuadraticEq_martingale_tfae hW hWF f).out 2 3

end QuadraticEquation

section DAlembertEquation

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
  {W : ℝ≥0 → Ω → ℝ}

/-- **Martingale characterization of measurable strictly positive solutions of d'Alembert's
functional equation**: for a Brownian motion `W` relative to `ℱ` under `P` and `f : ℝ → ℝ`, the
following three assertions are equivalent:
1. `f` is Lebesgue measurable (`AEMeasurable f volume`), strictly positive everywhere, and satisfies
   `Real.IsDAlembert f` (`f (x + y) + f (x - y) = 2 * f x * f y` for all `x, y : ℝ`);
2. `f` is Lebesgue measurable (`AEMeasurable f volume`), strictly positive everywhere, and even with
   `f 0 = 1`, `f (W t)` is `P`-integrable for every `t : ℝ≥0`, and `t ↦ f (W t) / E[f (W t)]` is a
   `P`-almost surely right-continuous `ℱ`-martingale;
3. `f x = Real.cosh (lam * x)` for all `x : ℝ` for some constant `lam : ℝ`. -/
theorem isDAlembert_pos_martingale_tfae
    (hW : IsBrownianReal W P) (hWF : IsFilteredPreBrownianReal ℱ W P) (f : ℝ → ℝ) :
    List.TFAE [
      AEMeasurable f volume ∧ (∀ x : ℝ, 0 < f x) ∧ Real.IsDAlembert f,
      AEMeasurable f volume ∧ (∀ x : ℝ, 0 < f x) ∧ Function.Even f ∧ f 0 = 1 ∧
        (∀ t : ℝ≥0, Integrable (fun ω ↦ f (W t ω)) P) ∧
        Martingale (fun t ω ↦ f (W t ω) / ∫ ω', f (W t ω') ∂P) ℱ P ∧
        (∀ᵐ ω ∂P, IsRightContinuous (fun t : ℝ≥0 ↦ f (W t ω) / ∫ ω', f (W t ω') ∂P)),
      ∃ lam : ℝ, ∀ x : ℝ, f x = Real.cosh (lam * x)] := by
  tfae_have 1 → 2 := by
    rintro ⟨hf, hf_pos, hd⟩
    obtain ⟨hf0, heven, hInt, _, _, hM, hcont⟩ :=
      martingale_div_integral_and_continuous_of_isDAlembert hWF hW hf hf_pos hd
    exact ⟨hf, hf_pos, heven, hf0, hInt, hM, hcont.mono fun _ hω ↦ hω.isRightContinuous⟩
  tfae_have 2 → 3 := by
    rintro ⟨hf, hf_pos, heven, hf0, hInt, hM, hrc⟩
    obtain ⟨a, _, b, _, lam, _, hfeq⟩ :=
      (martingale_div_integral_and_ae_isRightContinuous_iff hW hWF hf hf_pos).mp ⟨hInt, hM, hrc⟩
    have hab1 : a + b = 1 := by
      have h0 := hfeq 0
      simp only [hf0, mul_zero, Real.exp_zero, mul_one] at h0
      exact h0.symm
    refine ⟨lam, fun x ↦ ?_⟩
    by_cases hlam : lam = 0
    · subst hlam
      rw [hfeq x]
      simp only [zero_mul, neg_zero, Real.exp_zero, mul_one, Real.cosh_zero, hab1]
    · have hev1 : f (-1) = f 1 := heven 1
      rw [hfeq (-1), hfeq 1, show lam * (-1 : ℝ) = -lam by ring,
        show -lam * (-1 : ℝ) = lam by ring, mul_one, mul_one] at hev1
      have hprod : (a - b) * (Real.exp lam - Real.exp (-lam)) = 0 := by linarith
      have hexp_ne : Real.exp lam - Real.exp (-lam) ≠ 0 := by
        refine sub_ne_zero.mpr fun hexp ↦ ?_
        have harg := Real.exp_injective hexp
        exact hlam (by linarith)
      have hab_sub : a - b = 0 := (mul_eq_zero.mp hprod).resolve_right hexp_ne
      have ha_half : a = 1 / 2 := by linarith
      have hb_half : b = 1 / 2 := by linarith
      rw [hfeq x, ha_half, hb_half, Real.cosh_eq, neg_mul]
      ring
  tfae_have 3 → 1 := by
    rintro ⟨lam, hfeq⟩
    have hfun : f = fun x ↦ Real.cosh (lam * x) := funext hfeq
    rw [hfun]
    exact ⟨(Real.continuous_cosh.measurable.comp (measurable_const_mul lam)).aemeasurable,
      fun x ↦ Real.cosh_pos (lam * x), Real.isDAlembert_cosh_mul lam⟩
  tfae_finish

/-- Equivalence between Lebesgue measurable (`AEMeasurable f volume`) strictly positive solutions of
`Real.IsDAlembert` and Lebesgue measurable strictly positive even unit-normalized functions whose
normalized Brownian composition `t ↦ f (W t) / E[f (W t)]` is an integrable almost-surely
right-continuous `ℱ`-martingale. -/
theorem measurable_pos_and_isDAlembert_iff_martingale_div_integral
    (hW : IsBrownianReal W P) (hWF : IsFilteredPreBrownianReal ℱ W P) {f : ℝ → ℝ} :
    (AEMeasurable f volume ∧ (∀ x : ℝ, 0 < f x) ∧ Real.IsDAlembert f) ↔
      (AEMeasurable f volume ∧ (∀ x : ℝ, 0 < f x) ∧ Function.Even f ∧ f 0 = 1 ∧
        (∀ t : ℝ≥0, Integrable (fun ω ↦ f (W t ω)) P) ∧
        Martingale (fun t ω ↦ f (W t ω) / ∫ ω', f (W t ω') ∂P) ℱ P ∧
        (∀ᵐ ω ∂P, IsRightContinuous (fun t : ℝ≥0 ↦ f (W t ω) / ∫ ω', f (W t ω') ∂P))) :=
  (isDAlembert_pos_martingale_tfae hW hWF f).out 1 2

/-- Equivalence between Lebesgue measurable (`AEMeasurable f volume`) strictly positive even
unit-normalized functions whose normalized Brownian composition `t ↦ f (W t) / E[f (W t)]` is an
integrable almost-surely right-continuous `ℱ`-martingale and hyperbolic cosines
`f x = Real.cosh (lam * x)`. -/
theorem martingale_div_integral_even_iff_exists_cosh
    (hW : IsBrownianReal W P) (hWF : IsFilteredPreBrownianReal ℱ W P) {f : ℝ → ℝ} :
    (AEMeasurable f volume ∧ (∀ x : ℝ, 0 < f x) ∧ Function.Even f ∧ f 0 = 1 ∧
        (∀ t : ℝ≥0, Integrable (fun ω ↦ f (W t ω)) P) ∧
        Martingale (fun t ω ↦ f (W t ω) / ∫ ω', f (W t ω') ∂P) ℱ P ∧
        (∀ᵐ ω ∂P, IsRightContinuous (fun t : ℝ≥0 ↦ f (W t ω) / ∫ ω', f (W t ω') ∂P))) ↔
      ∃ lam : ℝ, ∀ x : ℝ, f x = Real.cosh (lam * x) :=
  (isDAlembert_pos_martingale_tfae hW hWF f).out 2 3

end DAlembertEquation



open ProbabilityTheory TauCeti.Probability TauCeti.Probability.IsFilteredPreBrownianReal

/-- **Probabilistic classification of Lebesgue measurable solutions of the quadratic functional
equation**: a function `f : ℝ → ℝ` is Lebesgue measurable (`AEMeasurable f volume`) and satisfies
`f (x + y) + f (x - y) = 2 * f x + 2 * f y` for all `x, y : ℝ` if and only if there exists `a : ℝ`
such that `f x = a * x ^ 2` for all `x : ℝ` (proved by instantiating
`isQuadraticEq_martingale_tfae` on `gluedWienerProcess` under `stdWienerInfinitePi`). -/
theorem measurable_and_isQuadraticEq_iff_exists_mul_sq {f : ℝ → ℝ} :
    (AEMeasurable f volume ∧ IsQuadraticEq f) ↔ ∃ a : ℝ, ∀ x : ℝ, f x = a * x ^ 2 :=
  (isQuadraticEq_martingale_tfae isBrownianReal_gluedWienerProcess
    isFilteredPreBrownianReal_gluedWienerProcess f).out 1 3

/-- **Probabilistic classification of Lebesgue measurable strictly positive solutions of
d'Alembert's functional equation**: a function `f : ℝ → ℝ` is Lebesgue measurable
(`AEMeasurable f volume`), strictly positive everywhere, and satisfies
`f (x + y) + f (x - y) = 2 * f x * f y` for all `x, y : ℝ` if and only if there exists `lam : ℝ`
such that `f x = Real.cosh (lam * x)` for all `x : ℝ` (proved by instantiating
`isDAlembert_pos_martingale_tfae` on `gluedWienerProcess` under `stdWienerInfinitePi`). -/
theorem measurable_pos_and_isDAlembert_iff_exists_cosh {f : ℝ → ℝ} :
    (AEMeasurable f volume ∧ (∀ x : ℝ, 0 < f x) ∧ IsDAlembert f) ↔
      ∃ lam : ℝ, ∀ x : ℝ, f x = Real.cosh (lam * x) :=
  (isDAlembert_pos_martingale_tfae isBrownianReal_gluedWienerProcess
    isFilteredPreBrownianReal_gluedWienerProcess f).out 1 3

/-- Symmetric exponential-average form of the classification of Lebesgue measurable strictly
positive solutions of d'Alembert's functional equation: `f` is Lebesgue measurable
(`AEMeasurable f volume`), strictly positive, and satisfies `IsDAlembert f` if and only if
`f x = (1 / 2) * (Real.exp (lam * x) + Real.exp (-lam * x))` for all `x : ℝ` for some constant
`lam : ℝ`. -/
theorem measurable_pos_and_isDAlembert_iff_exists_half_exp_add_exp {f : ℝ → ℝ} :
    (AEMeasurable f volume ∧ (∀ x : ℝ, 0 < f x) ∧ IsDAlembert f) ↔
      ∃ lam : ℝ, ∀ x : ℝ,
        f x = (1 / 2 : ℝ) * (Real.exp (lam * x) + Real.exp (-lam * x)) := by
  rw [measurable_pos_and_isDAlembert_iff_exists_cosh]
  constructor
  · rintro ⟨lam, hfeq⟩
    refine ⟨lam, fun x ↦ ?_⟩
    rw [hfeq x, Real.cosh_eq, neg_mul]
    ring
  · rintro ⟨lam, hfeq⟩
    refine ⟨lam, fun x ↦ ?_⟩
    rw [hfeq x, Real.cosh_eq, neg_mul]
    ring



section StandardWienerWitnesses

open ProbabilityTheory TauCeti.Probability TauCeti.Probability.IsFilteredPreBrownianReal

/-- Concrete intended-domain witness on standard Wiener space for the quadratic functional equation
martingale characterization: `f x = 5 * x ^ 2` satisfies `Papers.arxiv_2108_06694.IsQuadraticEq`,
has expectation
`E[f (W t)] = 5 * t` under `stdWienerInfinitePi`, and yields an almost-surely right-continuous
`gluedWienerNaturalFiltration`-martingale `t ↦ 5 * W_t ^ 2 - E[5 * W_t ^ 2]`. -/
theorem isQuadraticEq_martingale_five_mul_sq_gluedWienerProcess :
    let f : ℝ → ℝ := fun x ↦ 5 * x ^ 2
    Measurable f ∧ IsQuadraticEq f ∧ Function.Even f ∧ f 0 = 0 ∧
      (∀ t : ℝ≥0, Integrable (fun ω ↦ f (gluedWienerProcess t ω)) stdWienerInfinitePi) ∧
      (∀ t : ℝ≥0, ∫ ω, f (gluedWienerProcess t ω) ∂stdWienerInfinitePi = 5 * (t : ℝ)) ∧
      Martingale (fun t ω ↦ f (gluedWienerProcess t ω) -
        ∫ ω', f (gluedWienerProcess t ω') ∂stdWienerInfinitePi)
        gluedWienerNaturalFiltration stdWienerInfinitePi ∧
      (∀ᵐ ω ∂stdWienerInfinitePi, IsRightContinuous (fun t : ℝ≥0 ↦
        f (gluedWienerProcess t ω) -
          ∫ ω', f (gluedWienerProcess t ω') ∂stdWienerInfinitePi)) := by
  intro f
  have h31 := (isQuadraticEq_martingale_tfae isBrownianReal_gluedWienerProcess
    isFilteredPreBrownianReal_gluedWienerProcess f).out 3 1
  have h32 := (isQuadraticEq_martingale_tfae isBrownianReal_gluedWienerProcess
    isFilteredPreBrownianReal_gluedWienerProcess f).out 3 2
  have hex : ∃ a : ℝ, ∀ x : ℝ, f x = a * x ^ 2 := ⟨5, fun _ ↦ rfl⟩
  obtain ⟨_, hq⟩ := h31.mp hex
  have hf_meas : Measurable f := by fun_prop
  obtain ⟨_, heven, hf0, hInt, hM, hrc⟩ := h32.mp hex
  have hmean : ∀ t : ℝ≥0, ∫ ω, f (gluedWienerProcess t ω) ∂stdWienerInfinitePi = 5 * (t : ℝ) :=
    fun t ↦ by
      have hlaw := (isPreBrownianReal_gluedWienerProcess.hasLaw_eval t).integral_comp
        hf_meas.aestronglyMeasurable
      dsimp only [Function.comp_def, f] at hlaw ⊢
      rw [hlaw, integral_const_mul, TauCeti.Probability.integral_sq_gaussianReal]
      simp
  exact ⟨hf_meas, hq, heven, hf0, hInt, hmean, hM, hrc⟩

/-- Concrete intended-domain witness on standard Wiener space for the positive d'Alembert
functional equation martingale characterization: `f x = Real.cosh (3 * x)` satisfies
`Real.IsDAlembert`, has expectation `E[f (W t)] = Real.exp (9 * t / 2)` under
`stdWienerInfinitePi`, and yields an almost-surely right-continuous
`gluedWienerNaturalFiltration`-martingale `t ↦ Real.cosh (3 * W_t) / E[Real.cosh (3 * W_t)]`. -/
theorem isDAlembert_pos_martingale_cosh_three_mul_gluedWienerProcess :
    let f : ℝ → ℝ := fun x ↦ Real.cosh (3 * x)
    Measurable f ∧ (∀ x : ℝ, 0 < f x) ∧ Real.IsDAlembert f ∧ Function.Even f ∧ f 0 = 1 ∧
      (∀ t : ℝ≥0, Integrable (fun ω ↦ f (gluedWienerProcess t ω)) stdWienerInfinitePi) ∧
      (∀ t : ℝ≥0,
        ∫ ω, f (gluedWienerProcess t ω) ∂stdWienerInfinitePi = Real.exp (9 * (t : ℝ) / 2)) ∧
      Martingale (fun t ω ↦ f (gluedWienerProcess t ω) /
        ∫ ω', f (gluedWienerProcess t ω') ∂stdWienerInfinitePi)
        gluedWienerNaturalFiltration stdWienerInfinitePi ∧
      (∀ᵐ ω ∂stdWienerInfinitePi, IsRightContinuous (fun t : ℝ≥0 ↦
        f (gluedWienerProcess t ω) /
          ∫ ω', f (gluedWienerProcess t ω') ∂stdWienerInfinitePi)) := by
  intro f
  have h31 := (isDAlembert_pos_martingale_tfae isBrownianReal_gluedWienerProcess
    isFilteredPreBrownianReal_gluedWienerProcess f).out 3 1
  have h32 := (isDAlembert_pos_martingale_tfae isBrownianReal_gluedWienerProcess
    isFilteredPreBrownianReal_gluedWienerProcess f).out 3 2
  have hex : ∃ lam : ℝ, ∀ x : ℝ, f x = Real.cosh (lam * x) := ⟨3, fun _ ↦ rfl⟩
  obtain ⟨_, hf_pos, hd⟩ := h31.mp hex
  have hf_meas : Measurable f := by fun_prop
  obtain ⟨_, _, heven, hf0, hInt, hM, hrc⟩ := h32.mp hex
  have hmean : ∀ t : ℝ≥0,
      ∫ ω, f (gluedWienerProcess t ω) ∂stdWienerInfinitePi = Real.exp (9 * (t : ℝ) / 2) :=
    fun t ↦ by
      have hexp1 : ∫ ω, Real.exp (3 * gluedWienerProcess t ω) ∂stdWienerInfinitePi =
          Real.exp (9 * (t : ℝ) / 2) := by
        have h1 : (fun ω ↦ Real.exp (3 * gluedWienerProcess t ω)) =
            fun ω ↦ Real.exp (9 * (t : ℝ) / 2) *
              exponentialMartingale 3 gluedWienerProcess t ω := by
          ext ω; rw [exponentialMartingale_def, ← Real.exp_add]; ring_nf
        rw [h1, integral_const_mul,
          isPreBrownianReal_gluedWienerProcess.integral_exponentialMartingale, mul_one]
      have hexp2 : ∫ ω, Real.exp (-(3 * gluedWienerProcess t ω)) ∂stdWienerInfinitePi =
          Real.exp (9 * (t : ℝ) / 2) := by
        have h2 : (fun ω ↦ Real.exp (-(3 * gluedWienerProcess t ω))) =
            fun ω ↦ Real.exp (9 * (t : ℝ) / 2) *
              exponentialMartingale (-3) gluedWienerProcess t ω := by
          ext ω; rw [exponentialMartingale_def, ← Real.exp_add]; ring_nf
        rw [h2, integral_const_mul,
          isPreBrownianReal_gluedWienerProcess.integral_exponentialMartingale, mul_one]
      have hi1 := isPreBrownianReal_gluedWienerProcess.integrable_exp_mul_eval 3 t
      have hi2 : Integrable (fun ω ↦ Real.exp (-(3 * gluedWienerProcess t ω)))
          stdWienerInfinitePi := by
        simpa only [neg_mul] using
          isPreBrownianReal_gluedWienerProcess.integrable_exp_mul_eval (-3) t
      have hf_eq : (fun ω ↦ f (gluedWienerProcess t ω)) =
          fun ω ↦ (Real.exp (3 * gluedWienerProcess t ω) +
            Real.exp (-(3 * gluedWienerProcess t ω))) / 2 :=
        funext fun ω ↦ Real.cosh_eq (3 * gluedWienerProcess t ω)
      rw [hf_eq, integral_div, integral_add hi1 hi2, hexp1, hexp2]
      ring
  exact ⟨hf_meas, hf_pos, hd, heven, hf0, hInt, hmean, hM, hrc⟩

/-- Combined `[Nontrivial]` domain-authentic witness on `ℕ → C(unitInterval, ℝ)` under
`stdWienerInfinitePi`: exhibits a filtered standard Brownian motion simultaneously realizing
non-constant additive Cauchy (`f₁ x = 4 * x`), quadratic (`f₂ x = 5 * x ^ 2`), and strictly
positive d'Alembert (`f₃ x = Real.cosh (3 * x)`) Brownian martingale transformations. -/
theorem exists_gluedWiener_functional_equation_martingale_witnesses :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω)
      (P : @Measure Ω mΩ) (_ : @IsProbabilityMeasure Ω mΩ P)
      (ℱ : Filtration ℝ≥0 mΩ) (W : ℝ≥0 → Ω → ℝ),
      @IsBrownianReal Ω mΩ W P ∧
      @IsFilteredPreBrownianReal Ω mΩ ℱ W P ∧
      (@Martingale Ω ℝ ℝ≥0 _ mΩ _ _ (fun t ω ↦ 4 * W t ω) ℱ P) ∧
      (@Martingale Ω ℝ ℝ≥0 _ mΩ _ _
        (fun t ω ↦ 5 * W t ω ^ 2 - ∫ ω', 5 * W t ω' ^ 2 ∂P) ℱ P) ∧
      (@Martingale Ω ℝ ℝ≥0 _ mΩ _ _
        (fun t ω ↦ Real.cosh (3 * W t ω) / ∫ ω', Real.cosh (3 * W t ω') ∂P) ℱ P) := by
  have hlin : Martingale (fun t ω ↦ 4 * gluedWienerProcess t ω)
      gluedWienerNaturalFiltration stdWienerInfinitePi := by
    have h32 := (additive_cauchy_martingale_tfae isBrownianReal_gluedWienerProcess
      isFilteredPreBrownianReal_gluedWienerProcess (fun x : ℝ ↦ 4 * x)).out 3 2
    exact (h32.mp ⟨4, fun _ ↦ rfl⟩).2.1
  exact ⟨ℕ → C(unitInterval, ℝ), inferInstance, inferInstance, stdWienerInfinitePi, inferInstance,
    gluedWienerNaturalFiltration, gluedWienerProcess, isBrownianReal_gluedWienerProcess,
    isFilteredPreBrownianReal_gluedWienerProcess, hlin,
    isQuadraticEq_martingale_five_mul_sq_gluedWienerProcess.2.2.2.2.2.2.1,
    isDAlembert_pos_martingale_cosh_three_mul_gluedWienerProcess.2.2.2.2.2.2.2.1⟩

end StandardWienerWitnesses

end Papers.arxiv_2108_06694

end
