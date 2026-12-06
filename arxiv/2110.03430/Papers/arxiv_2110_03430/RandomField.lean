module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. R. Formica, E. Ostrovsky, L. Sirota,
   "Moment and exponential tail estimations for norms of random variables and random operators
   in mixed (anisotropic) Lebesgue-Riesz spaces", arXiv:2110.03430,
   https://arxiv.org/abs/2110.03430. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2110_03430.AnisotropicLp
public import Papers.arxiv_2110_03430.GrandLebesgue

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Moment and Exponential Tail Estimations for Norms of Random Fields

This module formalizes Section 2 and the random-field sharpness examples in Section 4 (Remarks A
and D) of Formica, Ostrovsky, and Sirota (`arXiv:2110.03430v1`) under standard Lean axioms.
Given $X = \prod_{k=1}^l X_k$ with $\sigma$-finite coordinate measures $\mu_k$, a probability (or
s-finite) space $(\Omega, P)$, and an a.e. strongly measurable random field
$\eta : X \times \Omega \to E$, we study the mixed Lebesgue–Riesz norm random variable
$\zeta(\omega) = \|\eta(\cdot, \omega)\|_{p, X}$ and the section moment majorant
$\psi[p](r) = \|x \mapsto \|\eta(x, \cdot)\|_{L^r(P)}\|_{p, X}$.

## Main declarations

* `Papers.arxiv_2110_03430.eRandomFieldNorm`, `Papers.arxiv_2110_03430.randomFieldNorm`,
  `Papers.arxiv_2110_03430.eFieldMomentMajorant`, `Papers.arxiv_2110_03430.fieldMomentMajorant`,
  `Papers.arxiv_2110_03430.aestronglyMeasurable_eRandomFieldNorm`,
  `Papers.arxiv_2110_03430.aestronglyMeasurable_randomFieldNorm`,
  `Papers.arxiv_2110_03430.fieldMomentMajorant_eq_toReal_eFieldMomentMajorant`,
  `Papers.arxiv_2110_03430.ofReal_fieldMomentMajorant_eq`.
* `Papers.arxiv_2110_03430.eLpNorm_eRandomFieldNorm_le`,
  `Papers.arxiv_2110_03430.eLpNorm_randomFieldNorm_le`,
  `Papers.arxiv_2110_03430.ae_memAnisotropicLp_of_eFieldMomentMajorant_lt_top`,
  `Papers.arxiv_2110_03430.lpNorm_randomFieldNorm_le`,
  `Papers.arxiv_2110_03430.rpow_integral_abs_randomFieldNorm_le`.
* `Papers.arxiv_2110_03430.eGrandLebesgueNorm_eRandomFieldNorm_le_one`,
  `Papers.arxiv_2110_03430.eGrandLebesgueNorm_randomFieldNorm_le_one`,
  `Papers.arxiv_2110_03430.eGrandLebesgueNormReal_randomFieldNorm_le_one`,
  `Papers.arxiv_2110_03430.grandLebesgueNormReal_randomFieldNorm_le_one`,
  `Papers.arxiv_2110_03430.memGrandLebesgueReal_randomFieldNorm`.
* `Papers.arxiv_2110_03430.measure_randomFieldNorm_gt_le_exp_neg_eRegionalYoungFenchel`,
  `Papers.arxiv_2110_03430.measure_randomFieldNorm_gt_le_exp_neg_regionalYoungFenchel`,
  `Papers.arxiv_2110_03430.measure_randomFieldNorm_gt_le_ofReal_exp_neg_regionalYoungFenchelReal`,
  `Papers.arxiv_2110_03430.not_randomFieldNorm_tail_le_exp_neg_unlogged_youngFenchel`.
* `Papers.arxiv_2110_03430.exists_prefactor_weibull_tail_of_fieldMomentMajorant_le`,
  `Papers.arxiv_2110_03430.exists_threshold_weibull_tail_of_fieldMomentMajorant_le`,
  `Papers.arxiv_2110_03430.weibull_tail_of_small_fieldMomentMajorant_le`,
  `Papers.arxiv_2110_03430.exists_randomFieldNorm_moment_le_of_weibull_tail`,
  `Papers.arxiv_2110_03430.not_prefactor_free_weibull_tail_of_fieldMomentMajorant_le`,
  `Papers.arxiv_2110_03430.exists_weibull_tail_randomField_infinite_fieldMomentMajorant`.
* `Papers.arxiv_2110_03430.rpow_integral_lpNorm_le_rpow_integral`,
  `Papers.arxiv_2110_03430.lpNorm_lpNorm_factorable_eq_one`,
  `Papers.arxiv_2110_03430.lpNorm_randomFieldNorm_one_factorable_eq_one`,
  `Papers.arxiv_2110_03430.lpNorm_randomFieldNorm_factorable_eq`,
  `Papers.arxiv_2110_03430.memLp_randomFieldNorm_factorable`.

## Source correspondence

* `main.tex`, Section 2 (lines 234–354): Eq. (6),
  Theorem 2.1 (Eq. (7)), Abstract line 80, Eq. (9), regional
  Young–Fenchel tail estimate, and Examples 2.1–2.2.
* `main.tex`, Section 4, Remarks A and D (lines 515–533, 558–564):
  1D and multidimensional factorable sharpness theorems.

## Formalization Notes

* `arXiv:2110.03430v1`, Section 2, lines 310 and 321 omit $\ln$ on $u$ in $\exp(-g_p(\ln u))$;
  refuted by `not_randomFieldNorm_tail_le_exp_neg_unlogged_youngFenchel` and repaired in
  `measure_randomFieldNorm_gt_le_ofReal_exp_neg_regionalYoungFenchelReal`.
* `arXiv:2110.03430v1`, Example 2.1 (lines 329–335): (a) prefactor-free $\exp(-C_2 u^m)$ on all
  $u \ge 1$ refuted by `not_prefactor_free_weibull_tail_of_fieldMomentMajorant_le`; (b) inverse
  bound controls $\|\zeta\|_{r, \Omega}$ (`exists_randomFieldNorm_moment_le_of_weibull_tail`) rather
  than $\psi[p](r)$ (`exists_weibull_tail_randomField_infinite_fieldMomentMajorant`).
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Real intervalIntegral
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2110_03430

/-! ### 1. Random Field Mixed Norm and Section Moment Majorant -/

section DefsAndBasicAPI
section PointwiseDefs
variable (l : ℕ) {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)] {Ω : Type*}

/-- Extended `l`-tuple mixed (anisotropic) Lebesgue–Riesz seminorm `ω ↦ ‖η(·, ω)‖_{p, X}` in
`ℝ≥0∞` of a random field `η : (∀ k, X k) × Ω → ε`. -/
def eRandomFieldNorm {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    (η : (∀ k, X k) × Ω → ε) (p : Fin l → ℝ≥0∞) (μ : ∀ k, Measure (X k)) (ω : Ω) : ℝ≥0∞ :=
  eAnisotropicNorm l (fun x ↦ η (x, ω)) p μ
/-- Real-valued `l`-tuple mixed (anisotropic) Lebesgue–Riesz seminorm `ζ(ω) = ‖η(·, ω)‖_{p, X}`
of a random field `η : (∀ k, X k) × Ω → ε`. -/
def randomFieldNorm {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    (η : (∀ k, X k) × Ω → ε) (p : Fin l → ℝ≥0∞) (μ : ∀ k, Measure (X k)) (ω : Ω) : ℝ :=
  anisotropicNorm l (fun x ↦ η (x, ω)) p μ
/-- Extended section moment majorant `r ↦ ‖x ↦ ‖η(x, ·)‖_{L^r(P)}‖_{p, X}` in `ℝ≥0∞` of a random
field `η : (∀ k, X k) × Ω → ε`. -/
def eFieldMomentMajorant [MeasurableSpace Ω] {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    (η : (∀ k, X k) × Ω → ε) (p : Fin l → ℝ≥0∞) (μ : ∀ k, Measure (X k)) (P : Measure Ω)
    (r : ℝ) : ℝ≥0∞ :=
  eAnisotropicNorm l (fun x ↦ eLpNorm (fun ω ↦ η (x, ω)) (ENNReal.ofReal r) P) p μ
/-- Real-valued section moment majorant `ψ[p](r) = ‖x ↦ ‖η(x, ·)‖_{L^r(P)}‖_{p, X}` of a random
field `η : (∀ k, X k) × Ω → E`. -/
def fieldMomentMajorant [MeasurableSpace Ω] {E : Type*} [NormedAddCommGroup E]
    (η : (∀ k, X k) × Ω → E) (p : Fin l → ℝ≥0∞) (μ : ∀ k, Measure (X k)) (P : Measure Ω)
    (r : ℝ) : ℝ :=
  anisotropicNorm l (fun x ↦ lpNorm (fun ω ↦ η (x, ω)) (ENNReal.ofReal r) P) p μ
theorem eRandomFieldNorm_def {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    (η : (∀ k, X k) × Ω → ε) (p : Fin l → ℝ≥0∞) (μ : ∀ k, Measure (X k)) :
    eRandomFieldNorm l η p μ = fun ω ↦ eAnisotropicNorm l (fun x ↦ η (x, ω)) p μ := rfl
@[grind =] theorem eRandomFieldNorm_apply {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    (η : (∀ k, X k) × Ω → ε) (p : Fin l → ℝ≥0∞) (μ : ∀ k, Measure (X k)) (ω : Ω) :
    eRandomFieldNorm l η p μ ω = eAnisotropicNorm l (fun x ↦ η (x, ω)) p μ := rfl
theorem randomFieldNorm_def {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    (η : (∀ k, X k) × Ω → ε) (p : Fin l → ℝ≥0∞) (μ : ∀ k, Measure (X k)) :
    randomFieldNorm l η p μ = fun ω ↦ anisotropicNorm l (fun x ↦ η (x, ω)) p μ := rfl
@[grind =] theorem randomFieldNorm_apply {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    (η : (∀ k, X k) × Ω → ε) (p : Fin l → ℝ≥0∞) (μ : ∀ k, Measure (X k)) (ω : Ω) :
    randomFieldNorm l η p μ ω = anisotropicNorm l (fun x ↦ η (x, ω)) p μ := rfl
theorem randomFieldNorm_eq_toReal_eRandomFieldNorm {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    (η : (∀ k, X k) × Ω → ε) (p : Fin l → ℝ≥0∞) (μ : ∀ k, Measure (X k)) (ω : Ω) :
    randomFieldNorm l η p μ ω = (eRandomFieldNorm l η p μ ω).toReal :=
  anisotropicNorm_def l (fun x ↦ η (x, ω)) p μ
@[simp] theorem randomFieldNorm_nonneg {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    (η : (∀ k, X k) × Ω → ε) (p : Fin l → ℝ≥0∞) (μ : ∀ k, Measure (X k)) (ω : Ω) :
    0 ≤ randomFieldNorm l η p μ ω :=
  anisotropicNorm_nonneg l (fun x ↦ η (x, ω)) p μ
@[simp, grind =] theorem abs_randomFieldNorm {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    (η : (∀ k, X k) × Ω → ε) (p : Fin l → ℝ≥0∞) (μ : ∀ k, Measure (X k)) (ω : Ω) :
    |randomFieldNorm l η p μ ω| = randomFieldNorm l η p μ ω :=
  abs_of_nonneg (randomFieldNorm_nonneg l η p μ ω)
theorem eFieldMomentMajorant_def [MeasurableSpace Ω] {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    (η : (∀ k, X k) × Ω → ε) (p : Fin l → ℝ≥0∞) (μ : ∀ k, Measure (X k)) (P : Measure Ω) :
    eFieldMomentMajorant l η p μ P =
      fun r ↦ eAnisotropicNorm l (fun x ↦ eLpNorm (fun ω ↦ η (x, ω)) (ENNReal.ofReal r) P) p μ :=
  rfl
@[grind =] theorem eFieldMomentMajorant_apply [MeasurableSpace Ω] {ε : Type*}
    [TopologicalSpace ε] [ENorm ε] (η : (∀ k, X k) × Ω → ε) (p : Fin l → ℝ≥0∞)
    (μ : ∀ k, Measure (X k)) (P : Measure Ω) (r : ℝ) : eFieldMomentMajorant l η p μ P r =
      eAnisotropicNorm l (fun x ↦ eLpNorm (fun ω ↦ η (x, ω)) (ENNReal.ofReal r) P) p μ := rfl
theorem fieldMomentMajorant_def [MeasurableSpace Ω] {E : Type*} [NormedAddCommGroup E]
    (η : (∀ k, X k) × Ω → E) (p : Fin l → ℝ≥0∞) (μ : ∀ k, Measure (X k)) (P : Measure Ω) :
    fieldMomentMajorant l η p μ P =
      fun r ↦ anisotropicNorm l (fun x ↦ lpNorm (fun ω ↦ η (x, ω)) (ENNReal.ofReal r) P) p μ :=
  rfl
@[grind =] theorem fieldMomentMajorant_apply [MeasurableSpace Ω] {E : Type*}
    [NormedAddCommGroup E] (η : (∀ k, X k) × Ω → E) (p : Fin l → ℝ≥0∞)
    (μ : ∀ k, Measure (X k)) (P : Measure Ω) (r : ℝ) : fieldMomentMajorant l η p μ P r =
      anisotropicNorm l (fun x ↦ lpNorm (fun ω ↦ η (x, ω)) (ENNReal.ofReal r) P) p μ := rfl
@[simp] theorem fieldMomentMajorant_nonneg [MeasurableSpace Ω] {E : Type*} [NormedAddCommGroup E]
    (η : (∀ k, X k) × Ω → E) (p : Fin l → ℝ≥0∞) (μ : ∀ k, Measure (X k)) (P : Measure Ω) (r : ℝ) :
    0 ≤ fieldMomentMajorant l η p μ P r :=
  anisotropicNorm_nonneg l _ p μ
@[simp, grind =] theorem eRandomFieldNorm_zero {ε : Type*} [TopologicalSpace ε]
    [ESeminormedAddMonoid ε] (p : Fin l → ℝ≥0∞) (μ : ∀ k, Measure (X k)) :
    eRandomFieldNorm l (0 : (∀ k, X k) × Ω → ε) p μ = 0 := by
  ext ω; exact eAnisotropicNorm_zero_fun l p μ
@[simp, grind =] theorem randomFieldNorm_zero {ε : Type*} [TopologicalSpace ε]
    [ESeminormedAddMonoid ε] (p : Fin l → ℝ≥0∞) (μ : ∀ k, Measure (X k)) :
    randomFieldNorm l (0 : (∀ k, X k) × Ω → ε) p μ = 0 := by
  ext ω; exact anisotropicNorm_zero_fun l p μ
@[simp, grind =] theorem eFieldMomentMajorant_zero [MeasurableSpace Ω] {ε : Type*}
    [TopologicalSpace ε] [ENormedAddMonoid ε] (p : Fin l → ℝ≥0∞) (μ : ∀ k, Measure (X k))
    (P : Measure Ω) : eFieldMomentMajorant l (0 : (∀ k, X k) × Ω → ε) p μ P = 0 := by
  ext r; rw [eFieldMomentMajorant_apply]
  have h0 : (fun x : ∀ k, X k ↦ eLpNorm (fun ω ↦ (0 : (∀ k, X k) × Ω → ε) (x, ω))
      (ENNReal.ofReal r) P) = 0 := by ext x; exact eLpNorm_zero
  rw [h0, eAnisotropicNorm_zero_fun]; rfl
@[simp, grind =] theorem fieldMomentMajorant_zero [MeasurableSpace Ω] {E : Type*}
    [NormedAddCommGroup E] (p : Fin l → ℝ≥0∞) (μ : ∀ k, Measure (X k)) (P : Measure Ω) :
    fieldMomentMajorant l (0 : (∀ k, X k) × Ω → E) p μ P = 0 := by
  ext r; rw [fieldMomentMajorant_apply l (0 : (∀ k, X k) × Ω → E)]
  have h0 : (fun x : ∀ k, X k ↦ lpNorm (fun ω ↦ (0 : (∀ k, X k) × Ω → E) (x, ω))
      (ENNReal.ofReal r) P) = 0 := by
    ext x; change (eLpNorm (0 : Ω → E) (ENNReal.ofReal r) P).toReal = 0
    rw [eLpNorm_zero, ENNReal.toReal_zero]
  rw [h0, anisotropicNorm_zero_fun l (ε := ℝ) p μ]; rfl
@[simp, grind =] theorem eRandomFieldNorm_neg {E : Type*} [NormedAddCommGroup E]
    (η : (∀ k, X k) × Ω → E) (p : Fin l → ℝ≥0∞) (μ : ∀ k, Measure (X k)) :
    eRandomFieldNorm l (-η) p μ = eRandomFieldNorm l η p μ := by
  ext ω; exact eAnisotropicNorm_neg l (fun x ↦ η (x, ω)) p μ
@[simp, grind =] theorem randomFieldNorm_neg {E : Type*} [NormedAddCommGroup E]
    (η : (∀ k, X k) × Ω → E) (p : Fin l → ℝ≥0∞) (μ : ∀ k, Measure (X k)) :
    randomFieldNorm l (-η) p μ = randomFieldNorm l η p μ := by
  ext ω; exact anisotropicNorm_neg l (fun x ↦ η (x, ω)) p μ
@[simp, grind =] theorem eFieldMomentMajorant_neg [MeasurableSpace Ω] {E : Type*}
    [NormedAddCommGroup E] (η : (∀ k, X k) × Ω → E) (p : Fin l → ℝ≥0∞)
    (μ : ∀ k, Measure (X k)) (P : Measure Ω) :
    eFieldMomentMajorant l (-η) p μ P = eFieldMomentMajorant l η p μ P := by
  ext r; rw [eFieldMomentMajorant_apply, eFieldMomentMajorant_apply]
  congr 1; ext x; exact eLpNorm_neg (fun ω ↦ η (x, ω)) (ENNReal.ofReal r) P
@[simp, grind =] theorem fieldMomentMajorant_neg [MeasurableSpace Ω] {E : Type*}
    [NormedAddCommGroup E] (η : (∀ k, X k) × Ω → E) (p : Fin l → ℝ≥0∞)
    (μ : ∀ k, Measure (X k)) (P : Measure Ω) :
    fieldMomentMajorant l (-η) p μ P = fieldMomentMajorant l η p μ P := by
  ext r; rw [fieldMomentMajorant_apply, fieldMomentMajorant_apply]
  congr 1; ext x; exact lpNorm_neg (fun ω ↦ η (x, ω)) (ENNReal.ofReal r) P
@[simp] theorem eRandomFieldNorm_enorm {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    (η : (∀ k, X k) × Ω → ε) (p : Fin l → ℝ≥0∞) (μ : ∀ k, Measure (X k)) :
    eRandomFieldNorm l (fun z ↦ ‖η z‖ₑ) p μ = eRandomFieldNorm l η p μ := by
  ext ω; exact eAnisotropicNorm_enorm l (fun x ↦ η (x, ω)) p μ
@[simp] theorem eRandomFieldNorm_norm {E : Type*} [NormedAddCommGroup E]
    (η : (∀ k, X k) × Ω → E) (p : Fin l → ℝ≥0∞) (μ : ∀ k, Measure (X k)) :
    eRandomFieldNorm l (fun z ↦ ‖η z‖) p μ = eRandomFieldNorm l η p μ := by
  ext ω; exact eAnisotropicNorm_norm l (fun x ↦ η (x, ω)) p μ
@[simp] theorem randomFieldNorm_norm {E : Type*} [NormedAddCommGroup E]
    (η : (∀ k, X k) × Ω → E) (p : Fin l → ℝ≥0∞) (μ : ∀ k, Measure (X k)) :
    randomFieldNorm l (fun z ↦ ‖η z‖) p μ = randomFieldNorm l η p μ := by
  ext ω; exact anisotropicNorm_norm l (fun x ↦ η (x, ω)) p μ
end PointwiseDefs

section MeasureAPI
variable (l : ℕ) {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
  {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
/-- Scalar homogeneity of `eRandomFieldNorm` at a fixed sample point `ω`. -/
theorem eRandomFieldNorm_const_smul_apply {Ω 𝕜 E : Type*} [NormedDivisionRing 𝕜]
    [NormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E] (c : 𝕜) {η : (∀ k, X k) × Ω → E}
    {ω : Ω} (hω : AEStronglyMeasurable (fun x ↦ η (x, ω)) (Measure.pi μ)) (p : Fin l → ℝ≥0∞) :
    eRandomFieldNorm l (c • η) p μ ω = ‖c‖ₑ * eRandomFieldNorm l η p μ ω :=
  eAnisotropicNorm_const_smul l c hω p
/-- Scalar homogeneity of `randomFieldNorm` at a fixed sample point `ω`. -/
theorem randomFieldNorm_const_smul_apply {Ω 𝕜 E : Type*} [NormedDivisionRing 𝕜]
    [NormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E] (c : 𝕜) {η : (∀ k, X k) × Ω → E}
    {ω : Ω} (hω : AEStronglyMeasurable (fun x ↦ η (x, ω)) (Measure.pi μ)) (p : Fin l → ℝ≥0∞) :
    randomFieldNorm l (c • η) p μ ω = ‖c‖ * randomFieldNorm l η p μ ω :=
  anisotropicNorm_const_smul l c hω p

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [SFinite P]
/-- Almost-everywhere scalar homogeneity of `eRandomFieldNorm` for a jointly measurable field. -/
theorem eRandomFieldNorm_const_smul_ae {𝕜 E : Type*} [NormedDivisionRing 𝕜] [NormedAddCommGroup E]
    [Module 𝕜 E] [NormSMulClass 𝕜 E] (c : 𝕜) {η : (∀ k, X k) × Ω → E}
    (hη : AEStronglyMeasurable η ((Measure.pi μ).prod P)) (p : Fin l → ℝ≥0∞) :
    eRandomFieldNorm l (c • η) p μ =ᵐ[P] fun ω ↦ ‖c‖ₑ * eRandomFieldNorm l η p μ ω := by
  filter_upwards [hη.prodMk_right] with ω hω using eRandomFieldNorm_const_smul_apply l c hω p
/-- Almost-everywhere scalar homogeneity of `randomFieldNorm` for a jointly measurable field. -/
theorem randomFieldNorm_const_smul_ae {𝕜 E : Type*} [NormedDivisionRing 𝕜] [NormedAddCommGroup E]
    [Module 𝕜 E] [NormSMulClass 𝕜 E] (c : 𝕜) {η : (∀ k, X k) × Ω → E}
    (hη : AEStronglyMeasurable η ((Measure.pi μ).prod P)) (p : Fin l → ℝ≥0∞) :
    randomFieldNorm l (c • η) p μ =ᵐ[P] fun ω ↦ ‖c‖ * randomFieldNorm l η p μ ω := by
  filter_upwards [hη.prodMk_right] with ω hω using randomFieldNorm_const_smul_apply l c hω p
/-- Scalar homogeneity of `eFieldMomentMajorant` for a jointly measurable random field. -/
theorem eFieldMomentMajorant_const_smul {𝕜 E : Type*} [NormedDivisionRing 𝕜] [NormedAddCommGroup E]
    [Module 𝕜 E] [NormSMulClass 𝕜 E] (c : 𝕜) {η : (∀ k, X k) × Ω → E}
    (hη : AEStronglyMeasurable η ((Measure.pi μ).prod P)) (p : Fin l → ℝ≥0∞) (r : ℝ) :
    eFieldMomentMajorant l (c • η) p μ P r = ‖c‖ₑ * eFieldMomentMajorant l η p μ P r := by
  rw [eFieldMomentMajorant_apply, eFieldMomentMajorant_apply]
  have hsec : (fun x : ∀ k, X k ↦ eLpNorm (fun ω ↦ (c • η) (x, ω)) (ENNReal.ofReal r) P) =
      fun x ↦ ‖c‖ₑ * eLpNorm (fun ω ↦ η (x, ω)) (ENNReal.ofReal r) P := by
    ext x; exact eLpNorm_const_smul c (fun ω ↦ η (x, ω)) (ENNReal.ofReal r) P
  rw [hsec]; exact eAnisotropicNorm_ennreal_const_mul l ‖c‖ₑ hη.eLpNorm_prod_right p
/-- Scalar homogeneity of `fieldMomentMajorant` for a jointly measurable random field. -/
theorem fieldMomentMajorant_const_smul {𝕜 E : Type*} [NormedDivisionRing 𝕜] [NormedAddCommGroup E]
    [Module 𝕜 E] [NormSMulClass 𝕜 E] (c : 𝕜) {η : (∀ k, X k) × Ω → E}
    (hη : AEStronglyMeasurable η ((Measure.pi μ).prod P)) (p : Fin l → ℝ≥0∞) (r : ℝ) :
    fieldMomentMajorant l (c • η) p μ P r = ‖c‖ * fieldMomentMajorant l η p μ P r := by
  rw [fieldMomentMajorant_apply, fieldMomentMajorant_apply]
  have hsec : (fun x : ∀ k, X k ↦ lpNorm (fun ω ↦ (c • η) (x, ω)) (ENNReal.ofReal r) P) =
      ‖c‖ • fun x ↦ lpNorm (fun ω ↦ η (x, ω)) (ENNReal.ofReal r) P := by
    ext x; change (eLpNorm (c • fun ω ↦ η (x, ω)) (ENNReal.ofReal r) P).toReal =
      ‖c‖ * (eLpNorm (fun ω ↦ η (x, ω)) (ENNReal.ofReal r) P).toReal
    rw [eLpNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm]
  have hmeas : AEStronglyMeasurable
      (fun x : ∀ k, X k ↦ lpNorm (fun ω ↦ η (x, ω)) (ENNReal.ofReal r) P) (Measure.pi μ) :=
    (ENNReal.measurable_toReal.comp_aemeasurable
      (hη.eLpNorm_prod_right (p := ENNReal.ofReal r)).aemeasurable).aestronglyMeasurable
  rw [hsec, anisotropicNorm_const_smul l ‖c‖ hmeas p, Real.norm_of_nonneg (norm_nonneg c)]
/-- Almost-everywhere congruence of `eRandomFieldNorm` under product-measure a.e. equality. -/
theorem eRandomFieldNorm_congr_ae {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    {η₁ η₂ : (∀ k, X k) × Ω → ε} (h : η₁ =ᵐ[(Measure.pi μ).prod P] η₂) (p : Fin l → ℝ≥0∞) :
    eRandomFieldNorm l η₁ p μ =ᵐ[P] eRandomFieldNorm l η₂ p μ := by
  have hswap := Measure.measurePreserving_swap.quasiMeasurePreserving.ae_eq_comp h
  filter_upwards [Measure.ae_ae_of_ae_prod hswap] with ω hω using eAnisotropicNorm_congr_ae l hω p
/-- Almost-everywhere congruence of `randomFieldNorm` under product-measure a.e. equality. -/
theorem randomFieldNorm_congr_ae {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    {η₁ η₂ : (∀ k, X k) × Ω → ε} (h : η₁ =ᵐ[(Measure.pi μ).prod P] η₂) (p : Fin l → ℝ≥0∞) :
    randomFieldNorm l η₁ p μ =ᵐ[P] randomFieldNorm l η₂ p μ := by
  filter_upwards [eRandomFieldNorm_congr_ae l h p] with ω hω
  simp only [randomFieldNorm_eq_toReal_eRandomFieldNorm, hω]
/-- Congruence of `eFieldMomentMajorant` under product-measure almost-everywhere equality. -/
theorem eFieldMomentMajorant_congr_ae {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    {η₁ η₂ : (∀ k, X k) × Ω → ε} (h : η₁ =ᵐ[(Measure.pi μ).prod P] η₂) (p : Fin l → ℝ≥0∞)
    (r : ℝ) : eFieldMomentMajorant l η₁ p μ P r = eFieldMomentMajorant l η₂ p μ P r := by
  rw [eFieldMomentMajorant_apply, eFieldMomentMajorant_apply]
  refine eAnisotropicNorm_congr_ae l ?_ p
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx using eLpNorm_congr_ae hx
/-- Congruence of `fieldMomentMajorant` under product-measure almost-everywhere equality. -/
theorem fieldMomentMajorant_congr_ae {E : Type*} [NormedAddCommGroup E]
    {η₁ η₂ : (∀ k, X k) × Ω → E} (h : η₁ =ᵐ[(Measure.pi μ).prod P] η₂) (p : Fin l → ℝ≥0∞)
    (r : ℝ) : fieldMomentMajorant l η₁ p μ P r = fieldMomentMajorant l η₂ p μ P r := by
  rw [fieldMomentMajorant_apply, fieldMomentMajorant_apply]
  refine anisotropicNorm_congr_ae l ?_ p
  filter_upwards [Measure.ae_ae_of_ae_prod h] with x hx; simp only [lpNorm, eLpNorm_congr_ae hx]
/-- Strong measurability of `eRandomFieldNorm l η p μ` on `(Ω, P)` for jointly measurable `η`. -/
theorem aestronglyMeasurable_eRandomFieldNorm {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    {η : (∀ k, X k) × Ω → ε} (hη : AEStronglyMeasurable η ((Measure.pi μ).prod P))
    (p : Fin l → ℝ≥0∞) : AEStronglyMeasurable (eRandomFieldNorm l η p μ) P :=
  aestronglyMeasurable_eAnisotropicNorm_prod_left l hη p
/-- Strong measurability of `randomFieldNorm l η p μ` on `(Ω, P)` for jointly measurable `η`. -/
theorem aestronglyMeasurable_randomFieldNorm {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    {η : (∀ k, X k) × Ω → ε} (hη : AEStronglyMeasurable η ((Measure.pi μ).prod P))
    (p : Fin l → ℝ≥0∞) : AEStronglyMeasurable (randomFieldNorm l η p μ) P :=
  aestronglyMeasurable_anisotropicNorm_prod_left l hη p
/-- When `∀ k, p k ≠ 0` and `eFieldMomentMajorant l η p μ P r < ∞`, the real-valued section
majorant `fieldMomentMajorant` equals `(eFieldMomentMajorant).toReal`. -/
theorem fieldMomentMajorant_eq_toReal_eFieldMomentMajorant {E : Type*} [NormedAddCommGroup E]
    {η : (∀ k, X k) × Ω → E} (hη : AEStronglyMeasurable η ((Measure.pi μ).prod P))
    {p : Fin l → ℝ≥0∞} (hp0 : ∀ k, p k ≠ 0) {r : ℝ} (hfin : eFieldMomentMajorant l η p μ P r < ∞) :
    fieldMomentMajorant l η p μ P r = (eFieldMomentMajorant l η p μ P r).toReal := by
  have hH_fin : ∀ᵐ x ∂Measure.pi μ, eLpNorm (fun ω ↦ η (x, ω)) (ENNReal.ofReal r) P < ∞ :=
    ae_lt_top_of_eAnisotropicNorm_lt_top l hη.eLpNorm_prod_right.aemeasurable hp0 hfin
  rw [fieldMomentMajorant_apply, anisotropicNorm_def, eFieldMomentMajorant_apply,
    ← eAnisotropicNorm_enorm l (fun x ↦ lpNorm (fun ω ↦ η (x, ω)) (ENNReal.ofReal r) P) p μ]
  congr 1; refine eAnisotropicNorm_congr_ae l ?_ p; filter_upwards [hH_fin] with x hx
  simp [lpNorm, Real.eNorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]
/-- When `∀ k, p k ≠ 0` and `eFieldMomentMajorant l η p μ P r < ∞`, lifting `fieldMomentMajorant`
via `ENNReal.ofReal` recovers `eFieldMomentMajorant`. -/
theorem ofReal_fieldMomentMajorant_eq {E : Type*} [NormedAddCommGroup E]
    {η : (∀ k, X k) × Ω → E} (hη : AEStronglyMeasurable η ((Measure.pi μ).prod P))
    {p : Fin l → ℝ≥0∞} (hp0 : ∀ k, p k ≠ 0) {r : ℝ} (hfin : eFieldMomentMajorant l η p μ P r < ∞) :
    ENNReal.ofReal (fieldMomentMajorant l η p μ P r) = eFieldMomentMajorant l η p μ P r := by
  rw [fieldMomentMajorant_eq_toReal_eFieldMomentMajorant l hη hp0 hfin,
    ENNReal.ofReal_toReal hfin.ne]
end MeasureAPI
end DefsAndBasicAPI

/-! ### 2. Moment Estimation and Almost-Sure Membership (Theorem 2.1) -/
section MomentEstimation
variable (l : ℕ) {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)] {Ω : Type*} [MeasurableSpace Ω]
  {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)] {P : Measure Ω} [SFinite P]
/-- Unconditional `ℝ≥0∞` moment bound `‖ζ‖_{L^r(P)} ≤ ψ[p](r)` for `eRandomFieldNorm` when
`maxExp p ≤ r`, requiring zero finiteness hypotheses. -/
theorem eLpNorm_eRandomFieldNorm_le [NeZero l] {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    {η : (∀ k, X k) × Ω → ε} (hη : AEStronglyMeasurable η ((Measure.pi μ).prod P))
    {p : Fin l → ℝ} {r : ℝ} (hr : maxExp p ≤ r) :
    eLpNorm (eRandomFieldNorm l η (ofRealVec p) μ) (ENNReal.ofReal r) P ≤
      eFieldMomentMajorant l η (ofRealVec p) μ P r :=
  eLpNorm_eAnisotropicNorm_le l hη fun k ↦ ENNReal.ofReal_le_ofReal ((le_maxExp p k).trans hr)
/-- Unconditional `ℝ≥0∞` moment bound for the real-valued norm `randomFieldNorm` when
`maxExp p ≤ r`, requiring zero finiteness hypotheses. -/
theorem eLpNorm_randomFieldNorm_le [NeZero l] {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    {η : (∀ k, X k) × Ω → ε} (hη : AEStronglyMeasurable η ((Measure.pi μ).prod P))
    {p : Fin l → ℝ} {r : ℝ} (hr : maxExp p ≤ r) :
    eLpNorm (randomFieldNorm l η (ofRealVec p) μ) (ENNReal.ofReal r) P ≤
      eFieldMomentMajorant l η (ofRealVec p) μ P r := by
  refine (eLpNorm_mono_eNorm (aestronglyMeasurable_randomFieldNorm l hη (ofRealVec p))
    fun ω ↦ ?_).trans (eLpNorm_eRandomFieldNorm_le l hη hr)
  simp [randomFieldNorm_eq_toReal_eRandomFieldNorm, Real.eNorm_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal_le]
/-- Sufficient condition for almost-sure membership of sample paths `x ↦ η(x, ω)` in `L(p, X)`:
if `∀ k, 1 ≤ p k`, `maxExp p ≤ r`, and `eFieldMomentMajorant l η (ofRealVec p) μ P r < ∞`, then
`η(·, ω) ∈ L(p, X)` for `P`-almost every `ω`. -/
theorem ae_memAnisotropicLp_of_eFieldMomentMajorant_lt_top [NeZero l] {ε : Type*}
    [TopologicalSpace ε] [ContinuousENorm ε] {η : (∀ k, X k) × Ω → ε}
    (hη : AEStronglyMeasurable η ((Measure.pi μ).prod P)) {p : Fin l → ℝ} (hp : ∀ k, 1 ≤ p k)
    {r : ℝ} (hr : maxExp p ≤ r) (hfin : eFieldMomentMajorant l η (ofRealVec p) μ P r < ∞) :
    ∀ᵐ ω ∂P, MemAnisotropicLp l (fun x ↦ η (x, ω)) (ofRealVec p) μ := by
  have hr_pos : 0 < r := zero_lt_one.trans_le ((one_le_maxExp hp).trans hr)
  have hlp_lt := (eLpNorm_eRandomFieldNorm_le l hη hr).trans_lt hfin
  have hae_fin := TauCeti.ae_lt_top_of_eLpNorm_ne_top (ENNReal.ofReal_pos.mpr hr_pos).ne' hlp_lt.ne
  filter_upwards [hη.prodMk_right, hae_fin] with ω hω_meas hω_fin using ⟨hω_meas, hω_fin⟩
/-- Real-valued `lpNorm` moment estimation and almost-sure sample-path membership for a random
field when `∀ k, 1 ≤ p k`, `maxExp p ≤ r`, and `eFieldMomentMajorant` is finite. -/
theorem lpNorm_randomFieldNorm_le [NeZero l] {E : Type*} [NormedAddCommGroup E]
    {η : (∀ k, X k) × Ω → E} (hη : AEStronglyMeasurable η ((Measure.pi μ).prod P))
    {p : Fin l → ℝ} (hp : ∀ k, 1 ≤ p k) {r : ℝ} (hr : maxExp p ≤ r)
    (hfin : eFieldMomentMajorant l η (ofRealVec p) μ P r < ∞) :
    (∀ᵐ ω ∂P, MemAnisotropicLp l (fun x ↦ η (x, ω)) (ofRealVec p) μ) ∧
      MemLp (randomFieldNorm l η (ofRealVec p) μ) (ENNReal.ofReal r) P ∧
      lpNorm (randomFieldNorm l η (ofRealVec p) μ) (ENNReal.ofReal r) P ≤
        fieldMomentMajorant l η (ofRealVec p) μ P r := by
  obtain ⟨hmem_ζ, -, hle⟩ := lpNorm_anisotropicNorm_le_of_maxExp_le l hη hp hr hfin
  exact ⟨ae_memAnisotropicLp_of_eFieldMomentMajorant_lt_top l hη hp hr hfin, hmem_ζ, hle⟩
/-- Expectation representation `(∫ ω, |ζ(ω)| ^ r ∂P) ^ (1 / r) = lpNorm ζ (ENNReal.ofReal r) P`
for `0 < r`. -/
theorem rpow_integral_abs_randomFieldNorm_eq_lpNorm {ε : Type*} [TopologicalSpace ε]
    [ContinuousENorm ε] {η : (∀ k, X k) × Ω → ε}
    (hη : AEStronglyMeasurable η ((Measure.pi μ).prod P)) (p : Fin l → ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    (∫ ω, |randomFieldNorm l η p μ ω| ^ r ∂P) ^ (1 / r) =
      lpNorm (randomFieldNorm l η p μ) (ENNReal.ofReal r) P := by
  simpa [ENNReal.toReal_ofReal hr.le, Real.norm_eq_abs] using
    (lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top
      (aestronglyMeasurable_randomFieldNorm l hη p)).symm
/-- Expectation moment equation and upper bound
`(∫ ω, |ζ(ω)| ^ r ∂P) ^ (1 / r) = ‖ζ‖_{L^r(P)} ≤ ψ[p](r)` for `∀ k, 1 ≤ p k`, `maxExp p ≤ r`,
and finite extended section moment majorant. -/
theorem rpow_integral_abs_randomFieldNorm_le [NeZero l] {E : Type*} [NormedAddCommGroup E]
    {η : (∀ k, X k) × Ω → E} (hη : AEStronglyMeasurable η ((Measure.pi μ).prod P))
    {p : Fin l → ℝ} (hp : ∀ k, 1 ≤ p k) {r : ℝ} (hr : maxExp p ≤ r)
    (hfin : eFieldMomentMajorant l η (ofRealVec p) μ P r < ∞) :
    (∫ ω, |randomFieldNorm l η (ofRealVec p) μ ω| ^ r ∂P) ^ (1 / r) =
        lpNorm (randomFieldNorm l η (ofRealVec p) μ) (ENNReal.ofReal r) P ∧
      (∫ ω, |randomFieldNorm l η (ofRealVec p) μ ω| ^ r ∂P) ^ (1 / r) ≤
        fieldMomentMajorant l η (ofRealVec p) μ P r := by
  have heq := rpow_integral_abs_randomFieldNorm_eq_lpNorm l hη (ofRealVec p)
    (zero_lt_one.trans_le ((one_le_maxExp hp).trans hr))
  exact ⟨heq, heq.trans_le (lpNorm_randomFieldNorm_le l hη hp hr hfin).2.2⟩
end MomentEstimation

/-! ### 3. Regional Grand Lebesgue Reformulation -/
section GrandLebesgueEstimate
variable (l : ℕ) [NeZero l] {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
  {Ω : Type*} [MeasurableSpace Ω] {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
  {P : Measure Ω} [SFinite P]
/-- Unconditional extended Grand Lebesgue unit-ball estimate for `eRandomFieldNorm` over any
regional interval `(a, b)` with `maxExp p ≤ a`. -/
theorem eGrandLebesgueNorm_eRandomFieldNorm_le_one {ε : Type*} [TopologicalSpace ε]
    [ContinuousENorm ε] {η : (∀ k, X k) × Ω → ε}
    (hη : AEStronglyMeasurable η ((Measure.pi μ).prod P)) {p : Fin l → ℝ} {a : ℝ}
    (ha : maxExp p ≤ a) (b : EReal) :
    eGrandLebesgueNorm (eFieldMomentMajorant l η (ofRealVec p) μ P) a b
      (eRandomFieldNorm l η (ofRealVec p) μ) P ≤ 1 := by
  rw [eGrandLebesgueNorm_le_one_iff]
  exact fun r har _ ↦ eLpNorm_eRandomFieldNorm_le l hη (ha.trans har.le)
/-- Unconditional extended Grand Lebesgue unit-ball estimate for `randomFieldNorm` relative to
`eFieldMomentMajorant` on `(a, b)` with `maxExp p ≤ a`. -/
theorem eGrandLebesgueNorm_randomFieldNorm_le_one {ε : Type*} [TopologicalSpace ε]
    [ContinuousENorm ε] {η : (∀ k, X k) × Ω → ε}
    (hη : AEStronglyMeasurable η ((Measure.pi μ).prod P)) {p : Fin l → ℝ} {a : ℝ}
    (ha : maxExp p ≤ a) (b : EReal) :
    eGrandLebesgueNorm (eFieldMomentMajorant l η (ofRealVec p) μ P) a b
      (randomFieldNorm l η (ofRealVec p) μ) P ≤ 1 := by
  rw [eGrandLebesgueNorm_le_one_iff]
  exact fun r har _ ↦ eLpNorm_randomFieldNorm_le l hη (ha.trans har.le)
/-- Real-majorant extended Grand Lebesgue unit-ball estimate when `eFieldMomentMajorant` is finite
on `(a, b)` with `maxExp p ≤ a` and `∀ k, 1 ≤ p k`. -/
theorem eGrandLebesgueNormReal_randomFieldNorm_le_one {E : Type*} [NormedAddCommGroup E]
    {η : (∀ k, X k) × Ω → E} (hη : AEStronglyMeasurable η ((Measure.pi μ).prod P))
    {p : Fin l → ℝ} (hp : ∀ k, 1 ≤ p k) {a : ℝ} (ha : maxExp p ≤ a) {b : EReal}
    (hfin : ∀ r : ℝ, a < r → (r : EReal) < b →
      eFieldMomentMajorant l η (ofRealVec p) μ P r < ∞) :
    eGrandLebesgueNormReal (fieldMomentMajorant l η (ofRealVec p) μ P) a b
      (randomFieldNorm l η (ofRealVec p) μ) P ≤ 1 := by
  rw [eGrandLebesgueNormReal_le_one_iff]; intro r har hrb
  have hp0 : ∀ k, ofRealVec p k ≠ 0 :=
    fun k ↦ ofRealVec_ne_zero (fun j ↦ zero_lt_one.trans_le (hp j)) k
  rw [ofReal_fieldMomentMajorant_eq l hη hp0 (hfin r har hrb)]
  exact eLpNorm_randomFieldNorm_le l hη (ha.trans har.le)
/-- Real-valued regional Grand Lebesgue norm bound `‖ζ‖_{Gψ[p]} ≤ 1` when `eFieldMomentMajorant`
is finite on `(a, b)`. -/
theorem grandLebesgueNormReal_randomFieldNorm_le_one {E : Type*} [NormedAddCommGroup E]
    {η : (∀ k, X k) × Ω → E} (hη : AEStronglyMeasurable η ((Measure.pi μ).prod P))
    {p : Fin l → ℝ} (hp : ∀ k, 1 ≤ p k) {a : ℝ} (ha : maxExp p ≤ a) {b : EReal}
    (hfin : ∀ r : ℝ, a < r → (r : EReal) < b →
      eFieldMomentMajorant l η (ofRealVec p) μ P r < ∞) :
    grandLebesgueNormReal (fieldMomentMajorant l η (ofRealVec p) μ P) a b
      (randomFieldNorm l η (ofRealVec p) μ) P ≤ 1 := by
  rw [grandLebesgueNormReal_def]; exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    (by simpa using eGrandLebesgueNormReal_randomFieldNorm_le_one l hη hp ha hfin)
/-- Membership in `MemGrandLebesgueReal` and almost-sure `MemAnisotropicLp` sample-path membership
when `eFieldMomentMajorant` is finite on a nonempty interval `(a, b)` with `maxExp p ≤ a`. -/
theorem memGrandLebesgueReal_randomFieldNorm {E : Type*} [NormedAddCommGroup E]
    {η : (∀ k, X k) × Ω → E} (hη : AEStronglyMeasurable η ((Measure.pi μ).prod P))
    {p : Fin l → ℝ} (hp : ∀ k, 1 ≤ p k) {a : ℝ} (ha : maxExp p ≤ a) {b : EReal}
    (hab : (a : EReal) < b)
    (hfin : ∀ r : ℝ, a < r → (r : EReal) < b →
      eFieldMomentMajorant l η (ofRealVec p) μ P r < ∞) :
    MemGrandLebesgueReal (fieldMomentMajorant l η (ofRealVec p) μ P) a b
        (randomFieldNorm l η (ofRealVec p) μ) P ∧
      ∀ᵐ ω ∂P, MemAnisotropicLp l (fun x ↦ η (x, ω)) (ofRealVec p) μ := by
  obtain ⟨r₀, har₀, hr₀b⟩ := grandExponentSet_nonempty_iff.mpr hab
  refine ⟨⟨aestronglyMeasurable_randomFieldNorm l hη (ofRealVec p),
    (eGrandLebesgueNormReal_randomFieldNorm_le_one l hη hp ha hfin).trans_lt ENNReal.one_lt_top⟩,
    ae_memAnisotropicLp_of_eFieldMomentMajorant_lt_top l hη hp (ha.trans har₀.le)
      (hfin r₀ har₀ hr₀b)⟩
end GrandLebesgueEstimate

/-! ### 4. Regional Young–Fenchel Exponential Tail Estimations and Erratum Counterexample -/
section ExponentialTailAndErratum1
section TailBounds
variable (l : ℕ) [NeZero l] {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
  {Ω : Type*} [MeasurableSpace Ω] {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
  {P : Measure Ω} [SFinite P]

/-- Unconditional regional Young–Fenchel exponential tail bound for `randomFieldNorm` via
`eRegionalYoungFenchel` at `Real.log u` (`0 < u`), requiring zero finiteness or `BddAbove`
hypotheses. -/
theorem measure_randomFieldNorm_gt_le_exp_neg_eRegionalYoungFenchel {ε : Type*}
    [TopologicalSpace ε] [ContinuousENorm ε] {η : (∀ k, X k) × Ω → ε}
    (hη : AEStronglyMeasurable η ((Measure.pi μ).prod P)) {p : Fin l → ℝ} (hp : ∀ k, 1 ≤ p k)
    {a : ℝ} (ha : maxExp p ≤ a) (b : EReal) {u : ℝ} (hu : 0 < u) :
    P {ω | u < |randomFieldNorm l η (ofRealVec p) μ ω|} ≤
      EReal.exp (- eRegionalYoungFenchel (eFieldMomentMajorant l η (ofRealVec p) μ P) a b
        (Real.log u)) :=
  measure_abs_gt_le_exp_neg_eRegionalYoungFenchel (zero_le_one.trans ((one_le_maxExp hp).trans ha))
    (eGrandLebesgueNorm_randomFieldNorm_le_one l hη ha b) hu
/-- Regional Young–Fenchel exponential tail bound for `randomFieldNorm` via `regionalYoungFenchel`
at `Real.log u` (`0 < u`) when `0 < ψ[p](r) < ∞` on `(a, b)`. -/
theorem measure_randomFieldNorm_gt_le_exp_neg_regionalYoungFenchel {E : Type*}
    [NormedAddCommGroup E] {η : (∀ k, X k) × Ω → E}
    (hη : AEStronglyMeasurable η ((Measure.pi μ).prod P)) {p : Fin l → ℝ} (hp : ∀ k, 1 ≤ p k)
    {a : ℝ} (ha : maxExp p ≤ a) {b : EReal}
    (hpos : ∀ r : ℝ, a < r → (r : EReal) < b → 0 < fieldMomentMajorant l η (ofRealVec p) μ P r)
    (hfin : ∀ r : ℝ, a < r → (r : EReal) < b →
      eFieldMomentMajorant l η (ofRealVec p) μ P r < ∞) {u : ℝ} (hu : 0 < u) :
    P {ω | u < |randomFieldNorm l η (ofRealVec p) μ ω|} ≤
      EReal.exp (- regionalYoungFenchel (fieldMomentMajorant l η (ofRealVec p) μ P) a b
        (Real.log u)) :=
  measure_abs_gt_le_exp_neg_regionalYoungFenchel (zero_le_one.trans ((one_le_maxExp hp).trans ha))
    hpos (eGrandLebesgueNormReal_randomFieldNorm_le_one l hη hp ha hfin) hu
/-- Real-valued `sSup` regional Young–Fenchel exponential tail bound when `(a, b)` is nonempty,
`0 < ψ[p](r) < ∞` on `(a, b)`, and the Legendre objective at `Real.log u` is bounded above. -/
theorem measure_randomFieldNorm_gt_le_ofReal_exp_neg_regionalYoungFenchelReal {E : Type*}
    [NormedAddCommGroup E] {η : (∀ k, X k) × Ω → E}
    (hη : AEStronglyMeasurable η ((Measure.pi μ).prod P)) {p : Fin l → ℝ} (hp : ∀ k, 1 ≤ p k)
    {a : ℝ} (ha : maxExp p ≤ a) {b : EReal} (hab : (a : EReal) < b)
    (hpos : ∀ r : ℝ, a < r → (r : EReal) < b → 0 < fieldMomentMajorant l η (ofRealVec p) μ P r)
    (hfin : ∀ r : ℝ, a < r → (r : EReal) < b →
      eFieldMomentMajorant l η (ofRealVec p) μ P r < ∞) {u : ℝ} (hu : 0 < u)
    (hbdd : BddAbove
      ((fun r : ℝ ↦ Real.log u * r - r * Real.log (fieldMomentMajorant l η (ofRealVec p) μ P r)) ''
        grandExponentSet a b)) :
    P {ω | u < |randomFieldNorm l η (ofRealVec p) μ ω|} ≤
      ENNReal.ofReal (Real.exp (- regionalYoungFenchelReal
        (fieldMomentMajorant l η (ofRealVec p) μ P) a b (Real.log u))) :=
  measure_abs_gt_le_ofReal_exp_neg_regionalYoungFenchelReal
    (zero_le_one.trans ((one_le_maxExp hp).trans ha)) hab hpos
    (eGrandLebesgueNormReal_randomFieldNorm_le_one l hη hp ha hfin) hu hbdd

end TailBounds

private lemma isProbabilityMeasure_volume_restrict_Ioo_zero_one :
    IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Ioo (0 : ℝ) 1)) := by
  refine ⟨?_⟩; rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Ioo]
  norm_num
private lemma eAnisotropicNorm_two_const_of_prob {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (c : ℝ≥0∞) {p : Fin 2 → ℝ} (hp : ∀ k, 1 ≤ p k) :
    eAnisotropicNorm 2 (fun _ : Fin 2 → ℝ ↦ c) (ofRealVec p) (fun _ ↦ μ₀) = c := by
  have hp0 : ∀ k, ofRealVec p k ≠ 0 :=
    fun k ↦ ofRealVec_ne_zero (fun j ↦ zero_lt_one.trans_le (hp j)) k
  have h1 : ∀ k, eLpNorm (fun _ : ℝ ↦ (1 : ℝ)) (ofRealVec p k) μ₀ = 1 := fun k ↦ by
    have hind : (fun _ : ℝ ↦ (1 : ℝ)) = Set.univ.indicator fun _ ↦ (1 : ℝ) := by ext; simp
    rw [hind, eLpNorm_indicator_const MeasurableSet.univ.nullMeasurableSet (hp0 k)
      (ofRealVec_ne_top p k), eNorm_one, one_mul, measure_univ, ENNReal.one_rpow]
  have hrew : (fun _ : Fin 2 → ℝ ↦ c) = fun _ : Fin 2 → ℝ ↦ c * ‖(1 : ℝ) * (1 : ℝ)‖ₑ := by ext; simp
  rw [hrew, eAnisotropicNorm_ennreal_const_mul 2 c aestronglyMeasurable_const,
    eAnisotropicNorm_enorm,
    eAnisotropicNorm_two_mul (𝕜 := ℝ) aestronglyMeasurable_const aestronglyMeasurable_const,
    h1 0, h1 1, mul_one, mul_one]
private lemma anisotropicNorm_two_const_of_prob {μ₀ : Measure ℝ} [IsProbabilityMeasure μ₀]
    (y : ℝ) {p : Fin 2 → ℝ} (hp : ∀ k, 1 ≤ p k) :
    anisotropicNorm 2 (fun _ : Fin 2 → ℝ ↦ y) (ofRealVec p) (fun _ ↦ μ₀) = |y| := by
  rw [anisotropicNorm_def, ← eAnisotropicNorm_enorm]
  have hrew : (fun _ : Fin 2 → ℝ ↦ ‖y‖ₑ) = fun _ : Fin 2 → ℝ ↦ ENNReal.ofReal |y| := by
    ext; exact Real.eNorm_eq_ofReal_abs y
  rw [hrew, eAnisotropicNorm_two_const_of_prob (ENNReal.ofReal |y|) hp,
    ENNReal.toReal_ofReal (abs_nonneg y)]
/-- Standing-assumption counterexample showing that evaluating the regional Young–Fenchel
transform at `u` rather than `Real.log u` fails for `u = 3 / 2 ≥ 1`: on `l = 2` with
`μ_k = volume.restrict (0, 1)` (separable, `σ`-finite, non-zero), `P = volume.restrict (0, 1)`,
`p = ![2, 3]` (`maxExp p = 3`), and `η ≡ 2`, both the finite-horizon `regionalYoungFenchelReal`
bound on `(3, 5)` and the infinite-horizon `regionalYoungFenchel` bound on `(3, ∞)` strictly
underestimate `P(|ζ| > u) = 1`. -/
theorem not_randomFieldNorm_tail_le_exp_neg_unlogged_youngFenchel :
    let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo 0 1)
    let μ : Fin 2 → Measure ℝ := fun _ ↦ μ₀; let P : Measure ℝ := μ₀
    let p : Fin 2 → ℝ := ![2, 3]; let η : (Fin 2 → ℝ) × ℝ → ℝ := fun _ ↦ 2; let u : ℝ := 3 / 2
    IsProbabilityMeasure P ∧ (∀ k, SigmaFinite (μ k)) ∧ (∀ k, IsSeparableMeasure (μ k)) ∧
      (∀ k, NeZero (μ k)) ∧ (∀ k, 1 ≤ p k) ∧ AEStronglyMeasurable η ((Measure.pi μ).prod P) ∧
      (∀ r : ℝ, maxExp p ≤ r → eFieldMomentMajorant 2 η (ofRealVec p) μ P r < ∞ ∧
        0 < fieldMomentMajorant 2 η (ofRealVec p) μ P r) ∧ 1 ≤ u ∧
      BddAbove ((fun r : ℝ ↦ u * r - r * Real.log (fieldMomentMajorant 2 η (ofRealVec p) μ P r)) ''
        grandExponentSet (maxExp p) ((5 : ℝ) : EReal)) ∧
      ¬ (P {ω | u < |randomFieldNorm 2 η (ofRealVec p) μ ω|} ≤
          ENNReal.ofReal (Real.exp (- regionalYoungFenchelReal
            (fieldMomentMajorant 2 η (ofRealVec p) μ P) (maxExp p) ((5 : ℝ) : EReal) u))) ∧
      ¬ (P {ω | u < |randomFieldNorm 2 η (ofRealVec p) μ ω|} ≤
          EReal.exp (- regionalYoungFenchel (fieldMomentMajorant 2 η (ofRealVec p) μ P)
            (maxExp p) ⊤ u)) := by
  dsimp only; let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo 0 1)
  have hprob : IsProbabilityMeasure μ₀ := isProbabilityMeasure_volume_restrict_Ioo_zero_one
  let p : Fin 2 → ℝ := ![2, 3]
  have hp : ∀ k : Fin 2, 1 ≤ p k := by intro k; fin_cases k <;> simp [p]
  have hmax : maxExp p = 3 := by
    refine le_antisymm (maxExp_le_iff.mpr fun k ↦ ?_) (by simpa [p] using le_maxExp p 1)
    fin_cases k <;> simp [p]; norm_num
  have hζ_eq : ∀ ω : ℝ, randomFieldNorm 2 (fun _ : (Fin 2 → ℝ) × ℝ ↦ (2 : ℝ))
      (ofRealVec p) (fun _ ↦ μ₀) ω = 2 := fun ω ↦ by
    rw [randomFieldNorm_apply, anisotropicNorm_two_const_of_prob (μ₀ := μ₀) 2 hp]; norm_num
  have hψ_e : ∀ {r : ℝ}, 0 < r → eFieldMomentMajorant 2 (fun _ : (Fin 2 → ℝ) × ℝ ↦ (2 : ℝ))
      (ofRealVec p) (fun _ ↦ μ₀) μ₀ r = ENNReal.ofReal 2 := fun {r} hr ↦ by
    rw [eFieldMomentMajorant_apply]
    have hsec : (fun x : Fin 2 → ℝ ↦ eLpNorm
        (fun ω ↦ (fun _ : (Fin 2 → ℝ) × ℝ ↦ (2 : ℝ)) (x, ω)) (ENNReal.ofReal r) μ₀) =
        fun _ ↦ ENNReal.ofReal 2 := by
      ext x; change eLpNorm (fun _ : ℝ ↦ (2 : ℝ)) (ENNReal.ofReal r) μ₀ = ENNReal.ofReal 2
      rw [eLpNorm_const (c := (2 : ℝ)) (ENNReal.ofReal_pos.mpr hr).ne'
        (IsProbabilityMeasure.ne_zero μ₀), measure_univ, ENNReal.one_rpow, mul_one,
        Real.eNorm_eq_ofReal_abs, abs_of_pos two_pos]
    rw [hsec]; exact eAnisotropicNorm_two_const_of_prob (μ₀ := μ₀) (ENNReal.ofReal 2) hp
  have hψ_r : ∀ {r : ℝ}, 0 < r → fieldMomentMajorant 2 (fun _ : (Fin 2 → ℝ) × ℝ ↦ (2 : ℝ))
      (ofRealVec p) (fun _ ↦ μ₀) μ₀ r = 2 := fun {r} hr ↦ by
    have hp0 : ∀ k, ofRealVec p k ≠ 0 :=
      fun k ↦ ofRealVec_ne_zero (fun j ↦ zero_lt_one.trans_le (hp j)) k
    rw [fieldMomentMajorant_eq_toReal_eFieldMomentMajorant 2 aestronglyMeasurable_const hp0
      ((hψ_e hr).trans_lt ENNReal.ofReal_lt_top), hψ_e hr, ENNReal.toReal_ofReal zero_le_two]
  have hlog2 : Real.log 2 < 1 := (Real.log_lt_iff_lt_exp two_pos).mpr
    (by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)])
  have hbdd : BddAbove ((fun r : ℝ ↦ (3 / 2 : ℝ) * r - r * Real.log
      (fieldMomentMajorant 2 (fun _ ↦ (2 : ℝ)) (ofRealVec p) (fun _ ↦ μ₀) μ₀ r)) ''
      grandExponentSet (maxExp p) ((5 : ℝ) : EReal)) := by
    refine ⟨5 * (3 / 2 - Real.log 2), ?_⟩; rintro _ ⟨r, hr, rfl⟩; dsimp only
    rw [hmax, grandExponentSet_coe, Set.mem_Ioo] at hr; rw [hψ_r (by linarith [hr.1])]; nlinarith
  have hmeas_univ : μ₀ {ω : ℝ | (3 / 2 : ℝ) <
      |randomFieldNorm 2 (fun _ ↦ (2 : ℝ)) (ofRealVec p) (fun _ ↦ μ₀) ω|} = 1 := by
    have hset : {ω : ℝ | (3 / 2 : ℝ) <
        |randomFieldNorm 2 (fun _ ↦ (2 : ℝ)) (ofRealVec p) (fun _ ↦ μ₀) ω|} = Set.univ := by
      ext ω; simp [hζ_eq ω]; norm_num
    rw [hset, measure_univ]
  refine ⟨hprob, fun _ ↦ inferInstance, fun _ ↦ isSeparableMeasure_volume_restrict_Ioo 0 1,
    fun _ ↦ inferInstance, hp, aestronglyMeasurable_const, fun r hr ↦ ?_, by norm_num, hbdd, ?_,
    ?_⟩
  · have hr_pos : 0 < r := by linarith [hmax]
    rw [hψ_e hr_pos, hψ_r hr_pos]; exact ⟨ENNReal.ofReal_lt_top, two_pos⟩
  · rw [hmeas_univ]; apply not_le_of_gt
    have hr4 : (4 : ℝ) ∈ grandExponentSet (maxExp p) ((5 : ℝ) : EReal) := by
      rw [hmax]; simp; norm_num
    have hle4 := le_regionalYoungFenchelReal
      (ψ := fieldMomentMajorant 2 (fun _ ↦ (2 : ℝ)) (ofRealVec p) (fun _ ↦ μ₀) μ₀)
      (v := 3 / 2) hr4.1 hr4.2 hbdd
    rw [hψ_r (by norm_num : (0 : ℝ) < 4)] at hle4
    exact ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by linarith)))
  · rw [hmeas_univ]; apply not_le_of_gt
    have hle4 := le_regionalYoungFenchel
      (ψ := fieldMomentMajorant 2 (fun _ ↦ (2 : ℝ)) (ofRealVec p) (fun _ ↦ μ₀) μ₀)
      (a := maxExp p) (b := ⊤) (v := 3 / 2) (r := 4) (by linarith [hmax]) (EReal.coe_lt_top 4)
    rw [hψ_r (by norm_num : (0 : ℝ) < 4)] at hle4
    have hgt := lt_of_lt_of_le (EReal.coe_pos.mpr (by linarith)) hle4
    exact EReal.exp_lt_one_iff.mpr (EReal.neg_lt_zero.mpr hgt)

end ExponentialTailAndErratum1

/-! ### 5. Polynomial Moment Growth vs. Stretched-Exponential Tails (Example 2.1 & Errata 2a, 2b) -/

section WeibullTailAndErratum2

section WeibullBounds
variable (l : ℕ) {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
  {Ω : Type*} [MeasurableSpace Ω] {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
private lemma eFieldMomentMajorant_le_of_fieldMomentMajorant_le {E : Type*} [NormedAddCommGroup E]
    {P : Measure Ω} [SFinite P] {η : (∀ k, X k) × Ω → E}
    (hη : AEStronglyMeasurable η ((Measure.pi μ).prod P)) {p : Fin l → ℝ} (hp : ∀ k, 1 ≤ p k)
    {r B : ℝ} (hfin : eFieldMomentMajorant l η (ofRealVec p) μ P r < ∞)
    (hle : fieldMomentMajorant l η (ofRealVec p) μ P r ≤ B) :
    eFieldMomentMajorant l η (ofRealVec p) μ P r ≤ ENNReal.ofReal B := by
  have hp0 : ∀ k, ofRealVec p k ≠ 0 :=
    fun k ↦ ofRealVec_ne_zero (fun j ↦ zero_lt_one.trans_le (hp j)) k
  rw [← ofReal_fieldMomentMajorant_eq l hη hp0 hfin]; exact ENNReal.ofReal_le_ofReal hle
/-- Global stretched-exponential tail bound with prefactor `Real.exp (maxExp p)` on a probability
space when `eFieldMomentMajorant ... r ≤ ENNReal.ofReal (C₁ * r ^ (1 / m))` for `r ≥ maxExp p`. -/
theorem exists_prefactor_weibull_tail_of_eFieldMomentMajorant_le [NeZero l] {ε : Type*}
    [TopologicalSpace ε] [ContinuousENorm ε] {P : Measure Ω} [IsProbabilityMeasure P]
    {η : (∀ k, X k) × Ω → ε} (hη : AEStronglyMeasurable η ((Measure.pi μ).prod P)) {p : Fin l → ℝ}
    (hp : ∀ k, 1 ≤ p k) {m C₁ : ℝ} (hm : 0 < m) (hC₁ : 0 < C₁) (hmom : ∀ r : ℝ, maxExp p ≤ r →
      eFieldMomentMajorant l η (ofRealVec p) μ P r ≤ ENNReal.ofReal (C₁ * r ^ (1 / m))) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ u : ℝ, 0 ≤ u → P {ω | u < |randomFieldNorm l η (ofRealVec p) μ ω|} ≤
      ENNReal.ofReal (Real.exp (maxExp p) * Real.exp (- C₂ * u ^ m)) :=
  exists_prefactor_weibull_tail_of_eLpNorm_rpow_le (zero_le_one.trans (one_le_maxExp hp)) hm hC₁
    fun r hr ↦ (eLpNorm_randomFieldNorm_le l hη hr.le).trans (hmom r hr.le)
/-- Global stretched-exponential tail bound with prefactor `Real.exp (maxExp p)` on a probability
space from `fieldMomentMajorant ... r ≤ C₁ * r ^ (1 / m)` and finite `eFieldMomentMajorant`. -/
theorem exists_prefactor_weibull_tail_of_fieldMomentMajorant_le [NeZero l] {E : Type*}
    [NormedAddCommGroup E] {P : Measure Ω} [IsProbabilityMeasure P]
    {η : (∀ k, X k) × Ω → E} (hη : AEStronglyMeasurable η ((Measure.pi μ).prod P)) {p : Fin l → ℝ}
    (hp : ∀ k, 1 ≤ p k) {m C₁ : ℝ} (hm : 0 < m) (hC₁ : 0 < C₁)
    (hfin : ∀ r : ℝ, maxExp p ≤ r → eFieldMomentMajorant l η (ofRealVec p) μ P r < ∞)
    (hmom : ∀ r, maxExp p ≤ r → fieldMomentMajorant l η (ofRealVec p) μ P r ≤ C₁ * r ^ (1 / m)) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ u : ℝ, 0 ≤ u → P {ω | u < |randomFieldNorm l η (ofRealVec p) μ ω|} ≤
      ENNReal.ofReal (Real.exp (maxExp p) * Real.exp (-C₂ * u ^ m)) :=
  exists_prefactor_weibull_tail_of_eFieldMomentMajorant_le l hη hp hm hC₁ fun r hr ↦
    eFieldMomentMajorant_le_of_fieldMomentMajorant_le l hη hp (hfin r hr) (hmom r hr)
/-- Prefactor-free stretched-exponential tail bound above an explicit threshold `u₀ ≥ 1` when
`eFieldMomentMajorant ... r ≤ ENNReal.ofReal (C₁ * r ^ (1 / m))` for `r ≥ maxExp p`. -/
theorem exists_threshold_weibull_tail_of_eFieldMomentMajorant_le [NeZero l] {ε : Type*}
    [TopologicalSpace ε] [ContinuousENorm ε] {P : Measure Ω} [SFinite P]
    {η : (∀ k, X k) × Ω → ε} (hη : AEStronglyMeasurable η ((Measure.pi μ).prod P)) {p : Fin l → ℝ}
    (hp : ∀ k, 1 ≤ p k) {m C₁ : ℝ} (hm : 0 < m) (hC₁ : 0 < C₁) (hmom : ∀ r : ℝ, maxExp p ≤ r →
      eFieldMomentMajorant l η (ofRealVec p) μ P r ≤ ENNReal.ofReal (C₁ * r ^ (1 / m))) :
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ u : ℝ, u₀ ≤ u →
      P {ω | u < |randomFieldNorm l η (ofRealVec p) μ ω|} ≤ ENNReal.ofReal (rexp (-C₂ * u ^ m)) :=
  exists_threshold_weibull_tail_of_eLpNorm_rpow_le (zero_le_one.trans (one_le_maxExp hp)) hm hC₁
    fun r hr ↦ (eLpNorm_randomFieldNorm_le l hη hr.le).trans (hmom r hr.le)
/-- Prefactor-free stretched-exponential tail bound above `u₀ ≥ 1` from `fieldMomentMajorant ... r
≤ C₁ * r ^ (1 / m)` and finiteness of `eFieldMomentMajorant` for `r ≥ maxExp p`. -/
theorem exists_threshold_weibull_tail_of_fieldMomentMajorant_le [NeZero l] {E : Type*}
    [NormedAddCommGroup E] {P : Measure Ω} [SFinite P]
    {η : (∀ k, X k) × Ω → E} (hη : AEStronglyMeasurable η ((Measure.pi μ).prod P)) {p : Fin l → ℝ}
    (hp : ∀ k, 1 ≤ p k) {m C₁ : ℝ} (hm : 0 < m) (hC₁ : 0 < C₁)
    (hfin : ∀ r : ℝ, maxExp p ≤ r → eFieldMomentMajorant l η (ofRealVec p) μ P r < ∞)
    (hmom : ∀ r, maxExp p ≤ r → fieldMomentMajorant l η (ofRealVec p) μ P r ≤ C₁ * r ^ (1 / m)) :
    ∃ u₀ : ℝ, 1 ≤ u₀ ∧ ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ u : ℝ, u₀ ≤ u →
      P {ω | u < |randomFieldNorm l η (ofRealVec p) μ ω|} ≤ ENNReal.ofReal (rexp (-C₂ * u ^ m)) :=
  exists_threshold_weibull_tail_of_eFieldMomentMajorant_le l hη hp hm hC₁ fun r hr ↦
    eFieldMomentMajorant_le_of_fieldMomentMajorant_le l hη hp (hfin r hr) (hmom r hr)
/-- Small-constant prefactor-free stretched-exponential tail bound on `u ≥ 1` when
`Real.exp 1 * C₁ * (maxExp p) ^ (1 / m) < 1`. -/
theorem weibull_tail_of_small_eFieldMomentMajorant_le [NeZero l] {ε : Type*} [TopologicalSpace ε]
    [ContinuousENorm ε] {P : Measure Ω} [SFinite P] {η : (∀ k, X k) × Ω → ε}
    (hη : AEStronglyMeasurable η ((Measure.pi μ).prod P)) {p : Fin l → ℝ} (hp : ∀ k, 1 ≤ p k)
    {m C₁ : ℝ} (hm : 0 < m) (hC₁ : 0 < C₁) (hsmall : Real.exp 1 * C₁ * (maxExp p) ^ (1 / m) < 1)
    (hmom : ∀ r : ℝ, maxExp p ≤ r →
      eFieldMomentMajorant l η (ofRealVec p) μ P r ≤ ENNReal.ofReal (C₁ * r ^ (1 / m))) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ u : ℝ, 1 ≤ u → P {ω | u < |randomFieldNorm l η (ofRealVec p) μ ω|} ≤
      ENNReal.ofReal (Real.exp (-C₂ * u ^ m)) :=
  weibull_tail_of_small_eLpNorm_rpow_le (zero_le_one.trans (one_le_maxExp hp)) hm hC₁ hsmall
    fun r hr ↦ (eLpNorm_randomFieldNorm_le l hη hr.le).trans (hmom r hr.le)
/-- Small-constant prefactor-free stretched-exponential tail bound on `u ≥ 1` from
`fieldMomentMajorant ... r ≤ C₁ * r ^ (1 / m)` when `Real.exp 1 * C₁ * (maxExp p) ^ (1 / m) < 1`. -/
theorem weibull_tail_of_small_fieldMomentMajorant_le [NeZero l] {E : Type*} [NormedAddCommGroup E]
    {P : Measure Ω} [SFinite P] {η : (∀ k, X k) × Ω → E}
    (hη : AEStronglyMeasurable η ((Measure.pi μ).prod P)) {p : Fin l → ℝ} (hp : ∀ k, 1 ≤ p k)
    {m C₁ : ℝ} (hm : 0 < m) (hC₁ : 0 < C₁) (hsmall : Real.exp 1 * C₁ * (maxExp p) ^ (1 / m) < 1)
    (hfin : ∀ r : ℝ, maxExp p ≤ r → eFieldMomentMajorant l η (ofRealVec p) μ P r < ∞)
    (hmom : ∀ r, maxExp p ≤ r → fieldMomentMajorant l η (ofRealVec p) μ P r ≤ C₁ * r ^ (1 / m)) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ u : ℝ, 1 ≤ u → P {ω | u < |randomFieldNorm l η (ofRealVec p) μ ω|} ≤
      ENNReal.ofReal (Real.exp (-C₂ * u ^ m)) :=
  weibull_tail_of_small_eFieldMomentMajorant_le l hη hp hm hC₁ hsmall fun r hr ↦
    eFieldMomentMajorant_le_of_fieldMomentMajorant_le l hη hp (hfin r hr) (hmom r hr)
/-- Converse stretched-exponential moment bound: on a probability space, if `randomFieldNorm` has
tail `P(|ζ| > u) ≤ exp (- C₂ * u ^ m)` for all `u ≥ 1`, then its `L^r(P)` norms satisfy
`lpNorm ζ (ENNReal.ofReal r) P ≤ C₁ * r ^ (1 / m)` for all `r ≥ 1`. -/
theorem exists_randomFieldNorm_moment_le_of_weibull_tail {ε : Type*} [TopologicalSpace ε]
    [ContinuousENorm ε] {P : Measure Ω} [IsProbabilityMeasure P] {η : (∀ k, X k) × Ω → ε}
    (hη : AEStronglyMeasurable η ((Measure.pi μ).prod P)) (p : Fin l → ℝ) {m C₂ : ℝ} (hm : 0 < m)
    (hC₂ : 0 < C₂) (htail : ∀ u : ℝ, 1 ≤ u → P {ω | u < |randomFieldNorm l η (ofRealVec p) μ ω|} ≤
      ENNReal.ofReal (Real.exp (- C₂ * u ^ m))) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ r : ℝ, 1 ≤ r →
      lpNorm (randomFieldNorm l η (ofRealVec p) μ) (ENNReal.ofReal r) P ≤ C₁ * r ^ (1 / m) :=
  exists_lpNorm_rpow_le_of_weibull_tail
    (aestronglyMeasurable_randomFieldNorm l hη (ofRealVec p)) hm hC₂ htail
end WeibullBounds

/-- Standing-assumption counterexample showing that polynomial growth
`ψ[p](r) ≤ C₁ * r ^ (1 / m)` for all `r ≥ 1` does not imply a prefactor-free stretched-exponential
tail `P(|ζ| > u) ≤ exp (- C₂ * u ^ m)` on all `u ≥ 1`: on `l = 2` with `μ_k = volume.restrict
(0, 1)`, `p = ![1, 2]`, `P = weibullMeasure m 1` (`0 < m`), and `η(x, ω) = 2 + |ω|`, all standing
hypotheses hold yet `P(|ζ| > 3 / 2) = 1`. -/
theorem not_prefactor_free_weibull_tail_of_fieldMomentMajorant_le {m : ℝ} (hm : 0 < m) :
    let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo 0 1)
    let μ : Fin 2 → Measure ℝ := fun _ ↦ μ₀
    let P : Measure ℝ := TauCeti.Probability.weibullMeasure m 1
    let p : Fin 2 → ℝ := ![1, 2]; let η : (Fin 2 → ℝ) × ℝ → ℝ := fun z ↦ 2 + |z.2|
    IsProbabilityMeasure P ∧ (∀ k, SigmaFinite (μ k)) ∧ (∀ k, IsSeparableMeasure (μ k)) ∧
      (∀ k, NeZero (μ k)) ∧ (∀ k, 1 ≤ p k) ∧ AEStronglyMeasurable η ((Measure.pi μ).prod P) ∧
      (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ r : ℝ, 1 ≤ r → eFieldMomentMajorant 2 η (ofRealVec p) μ P r < ∞ ∧
        fieldMomentMajorant 2 η (ofRealVec p) μ P r ≤ C₁ * r ^ (1 / m)) ∧
      ¬ ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ u : ℝ, 1 ≤ u →
        P {ω | u < |randomFieldNorm 2 η (ofRealVec p) μ ω|} ≤
          ENNReal.ofReal (Real.exp (- C₂ * u ^ m)) := by
  dsimp only; let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo 0 1)
  have _ : IsProbabilityMeasure μ₀ := isProbabilityMeasure_volume_restrict_Ioo_zero_one
  let P : Measure ℝ := TauCeti.Probability.weibullMeasure m 1
  let p : Fin 2 → ℝ := ![1, 2]; let η : (Fin 2 → ℝ) × ℝ → ℝ := fun z ↦ 2 + |z.2|
  have hp : ∀ k : Fin 2, 1 ≤ p k := by intro k; fin_cases k <;> simp [p]
  have hp0 : ∀ k, ofRealVec p k ≠ 0 :=
    fun k ↦ ofRealVec_ne_zero (fun j ↦ zero_lt_one.trans_le (hp j)) k
  obtain ⟨hprobP, -, -, ⟨C₁, hC₁, hmom_base⟩, hnot_tail⟩ :=
    not_prefactor_free_weibull_tail_add_const_weibullMeasure hm
  have _ : IsProbabilityMeasure P := hprobP
  have hη_meas : AEStronglyMeasurable η ((Measure.pi fun _ : Fin 2 ↦ μ₀).prod P) :=
    (measurable_const.add (continuous_abs.measurable.comp measurable_snd)).aestronglyMeasurable
  have hζ_eq : ∀ ω : ℝ, randomFieldNorm 2 η (ofRealVec p) (fun _ ↦ μ₀) ω = 2 + |ω| := fun ω ↦ by
    rw [randomFieldNorm_apply]
    change anisotropicNorm 2 (fun _ : Fin 2 → ℝ ↦ 2 + |ω|) (ofRealVec p) (fun _ ↦ μ₀) = 2 + |ω|
    rw [anisotropicNorm_two_const_of_prob (μ₀ := μ₀) (2 + |ω|) hp, abs_of_pos (by positivity)]
  refine ⟨hprobP, fun _ ↦ inferInstance, fun _ ↦ isSeparableMeasure_volume_restrict_Ioo 0 1,
    fun _ ↦ inferInstance, hp, hη_meas, ⟨C₁, hC₁, fun r hr ↦ ?_⟩, ?_⟩
  · have he_eq : eFieldMomentMajorant 2 η (ofRealVec p) (fun _ ↦ μ₀) P r =
        eLpNorm (fun ω : ℝ ↦ 2 + |ω|) (ENNReal.ofReal r) P := by
      rw [eFieldMomentMajorant_apply]
      change eAnisotropicNorm 2 (fun _ : Fin 2 → ℝ ↦
        eLpNorm (fun ω : ℝ ↦ 2 + |ω|) (ENNReal.ofReal r) P) (ofRealVec p) (fun _ ↦ μ₀) = _
      exact eAnisotropicNorm_two_const_of_prob (μ₀ := μ₀) _ hp
    have hle := he_eq.trans_le (hmom_base r hr)
    have hlt := hle.trans_lt ENNReal.ofReal_lt_top
    refine ⟨hlt, ?_⟩
    rw [fieldMomentMajorant_eq_toReal_eFieldMomentMajorant 2 hη_meas hp0 hlt]
    exact ENNReal.toReal_le_of_le_ofReal
      (mul_nonneg hC₁.le (Real.rpow_nonneg (zero_le_one.trans hr) _)) hle
  · intro ⟨C₂, hC₂, htail⟩; refine hnot_tail ⟨C₂, hC₂, fun u hu ↦ ?_⟩
    have hset : {y : ℝ | u < |(fun y : ℝ ↦ 2 + abs y) y|} =
        {ω : ℝ | u < |randomFieldNorm 2 η (ofRealVec p) (fun _ ↦ μ₀) ω|} := by
      ext y; simp only [Set.mem_ofPred_eq, hζ_eq y, abs_of_pos (by positivity : (0 : ℝ) < 2 + |y|)]
    rw [hset]; exact htail u hu
private def movingSingularityShift (x₀ ω : ℝ) : ℝ :=
  if ω < x₀ then x₀ - ω else x₀ - ω + 1
private def movingSingularityField (z : (Fin 1 → ℝ) × ℝ) : ℝ :=
  let t := movingSingularityShift (z.1 0) z.2
  if t ∈ Set.Ioo (0 : ℝ) 1 then (1 / 2 : ℝ) * t ^ (-1 / 2 : ℝ) else 0
private lemma measurable_movingSingularityField : Measurable movingSingularityField := by
  have hx₀ : Measurable fun z : (Fin 1 → ℝ) × ℝ ↦ z.1 0 :=
    (measurable_pi_apply 0).comp measurable_fst
  have ht : Measurable fun z : (Fin 1 → ℝ) × ℝ ↦ movingSingularityShift (z.1 0) z.2 :=
    Measurable.ite (measurableSet_lt measurable_snd hx₀) (hx₀.sub measurable_snd)
      ((hx₀.sub measurable_snd).add measurable_const)
  have hker : Measurable
      ((Set.Ioo (0 : ℝ) 1).indicator fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ (-1 / 2 : ℝ)) :=
    (measurable_const.mul (measurable_id.pow_const (-1 / 2 : ℝ))).indicator measurableSet_Ioo
  have heq : movingSingularityField =
      ((Set.Ioo (0 : ℝ) 1).indicator fun u : ℝ ↦ (1 / 2 : ℝ) * u ^ (-1 / 2 : ℝ)) ∘
        fun z : (Fin 1 → ℝ) × ℝ ↦ movingSingularityShift (z.1 0) z.2 := by
    ext z; simp [movingSingularityField, Set.indicator]
  rw [heq]; exact hker.comp ht
private lemma randomFieldNorm_movingSingularityField_eq_one {ω : ℝ} (hω : ω ∈ Set.Ioo (0 : ℝ) 1) :
    randomFieldNorm 1 movingSingularityField (ofRealVec ![1])
      (fun _ ↦ (volume : Measure ℝ).restrict (Set.Ioo 0 1)) ω = 1 := by
  let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo 0 1)
  let g : ℝ → ℝ := fun x₀ ↦ movingSingularityField (fun _ ↦ x₀, ω)
  let φ₀ : ℝ → ℝ := fun u ↦ (1 / 2 : ℝ) * u ^ (-1 / 2 : ℝ)
  have hφ₀_int : ∀ a b : ℝ, IntervalIntegrable φ₀ volume a b := fun a b ↦
    (intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)).const_mul (1 / 2)
  have hg_nonneg : ∀ x₀ : ℝ, 0 ≤ g x₀ := fun x₀ ↦ by
    dsimp [g, movingSingularityField]; split_ifs with ht
    · exact mul_nonneg (by norm_num) (Real.rpow_nonneg ht.1.le _)
    · exact le_rfl
  have hg_ae_left : g =ᵐ[volume.restrict (Set.uIoc (0 : ℝ) ω)] fun x₀ ↦ φ₀ (x₀ + (1 - ω)) := by
    rw [uIoc_of_le hω.1.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x₀ hx₀
    have ht_eq : movingSingularityShift x₀ ω = x₀ + (1 - ω) := by
      rw [movingSingularityShift, ite_eq_right_iff.mpr fun h ↦ (not_lt.mpr hx₀.2.le h).elim]; ring
    have ht_mem : x₀ + (1 - ω) ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨by linarith [hx₀.1, hω.2], by linarith [hx₀.2]⟩
    dsimp [g, φ₀, movingSingularityField]; rw [ht_eq, ite_eq_left_iff.mpr fun h ↦ (h ht_mem).elim]
  have hg_ae_right : g =ᵐ[volume.restrict (Set.uIoc ω (1 : ℝ))] fun x₀ ↦ φ₀ (x₀ - ω) := by
    rw [uIoc_of_le hω.2.le, Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x₀ hx₀
    have ht_eq : movingSingularityShift x₀ ω = x₀ - ω := by
      rw [movingSingularityShift, ite_eq_left_iff.mpr fun h ↦ (h hx₀.1).elim]
    have ht_mem : x₀ - ω ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hx₀.1], by linarith [hx₀.2, hω.1]⟩
    dsimp [g, φ₀, movingSingularityField]; rw [ht_eq, ite_eq_left_iff.mpr fun h ↦ (h ht_mem).elim]
  have hint_left : IntervalIntegrable g volume 0 ω := by
    have hc := (hφ₀_int (1 - ω) 1).comp_add_right (1 - ω); rw [sub_self, sub_sub_cancel] at hc
    exact hc.congr_ae hg_ae_left.symm
  have hint_right : IntervalIntegrable g volume ω 1 := by
    have hc : IntervalIntegrable (fun x ↦ φ₀ (x - ω)) volume ω 1 := by
      convert (hφ₀_int 0 (1 - ω)).comp_sub_right ω using 2 <;> ring
    exact hc.congr_ae hg_ae_right.symm
  have hint_on : Integrable g μ₀ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (hint_left.trans hint_right)
  have hval_left : ∫ x₀ in (0 : ℝ)..ω, g x₀ = ∫ u in (1 - ω)..1, φ₀ u := by
    rw [intervalIntegral.integral_congr_ae_restrict hg_ae_left,
      intervalIntegral.integral_comp_add_right]; congr 1 <;> ring
  have hval_right : ∫ x₀ in ω..(1 : ℝ), g x₀ = ∫ u in (0 : ℝ)..(1 - ω), φ₀ u := by
    rw [intervalIntegral.integral_congr_ae_restrict hg_ae_right,
      intervalIntegral.integral_comp_sub_right, sub_self]
  have hval_01 : ∫ x₀ in (0 : ℝ)..1, g x₀ = 1 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint_left hint_right,
      hval_left, hval_right, add_comm,
      intervalIntegral.integral_add_adjacent_intervals (hφ₀_int 0 (1 - ω)) (hφ₀_int (1 - ω) 1)]
    dsimp [φ₀]; rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
    norm_num
  have h_sec_eq : (fun x : Fin 1 → ℝ ↦ movingSingularityField (x, ω)) = fun x ↦ g (x 0) := by
    ext x
    exact congrArg movingSingularityField (Prod.ext (by ext k; rw [Subsingleton.elim k 0]) rfl)
  have hp_eq : ofRealVec (![1] : Fin 1 → ℝ) = fun _ ↦ 1 := by
    ext k; rw [Subsingleton.elim k 0]; simp
  rw [randomFieldNorm_apply, anisotropicNorm_def, h_sec_eq, hp_eq,
    eAnisotropicNorm_one_const hint_on.aestronglyMeasurable 1]
  change lpNorm g 1 μ₀ = 1; rw [lpNorm_one_eq_integral_norm hint_on.aestronglyMeasurable]
  have hnorm_eq : (∫ x₀, ‖g x₀‖ ∂μ₀) = ∫ x₀ in Set.Ioo (0 : ℝ) 1, g x₀ :=
    integral_congr_ae (ae_of_all _ fun x₀ ↦ Real.norm_of_nonneg (hg_nonneg x₀))
  rw [hnorm_eq, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    hval_01]
private lemma eLpNorm_movingSingularityField_eq_top {x₀ r : ℝ} (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hr : 2 ≤ r) :
    eLpNorm (fun ω ↦ movingSingularityField (fun _ ↦ x₀, ω)) (ENNReal.ofReal r)
      ((volume : Measure ℝ).restrict (Set.Ioo 0 1)) = ∞ := by
  by_contra hne; let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo 0 1)
  have hr_pos : 0 < r := by linarith
  have hmem : MemLp (fun ω ↦ movingSingularityField (fun _ ↦ x₀, ω)) (ENNReal.ofReal r) μ₀ :=
    lt_top_iff_ne_top.mpr hne
  have hint : IntegrableOn (fun ω ↦ ‖movingSingularityField (fun _ ↦ x₀, ω)‖ ^ r)
      (Set.Ioo 0 x₀) volume := by
    have h1 := hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr_pos).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hr_pos.le] at h1
    exact IntegrableOn.mono_set h1 (Set.Ioo_subset_Ioo_right hx₀.2.le)
  have hcongr : EqOn (fun ω : ℝ ↦ (2 : ℝ) ^ r * ‖movingSingularityField (fun _ ↦ x₀, ω)‖ ^ r)
      (fun ω : ℝ ↦ (x₀ - ω) ^ (-r / 2)) (Set.Ioo 0 x₀) := by
    intro ω hω
    have ht : x₀ - ω ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hω.2], by linarith [hω.1, hx₀.2]⟩
    have hval : movingSingularityField (fun _ ↦ x₀, ω) =
        (1 / 2 : ℝ) * (x₀ - ω) ^ (-1 / 2 : ℝ) := by
      simp [movingSingularityField, movingSingularityShift, hω.2, ht]
    have hpos_val : 0 ≤ (1 / 2 : ℝ) * (x₀ - ω) ^ (-1 / 2 : ℝ) :=
      mul_nonneg (by norm_num) (Real.rpow_nonneg ht.1.le _)
    dsimp only; rw [hval, Real.norm_of_nonneg hpos_val,
      Real.mul_rpow (by norm_num) (Real.rpow_nonneg ht.1.le _), ← Real.rpow_mul ht.1.le,
      show (-1 / 2 : ℝ) * r = -r / 2 by ring, ← mul_assoc, ← Real.mul_rpow (by norm_num)
        (by norm_num)]
    norm_num
  have hint_ivl : IntervalIntegrable (fun ω : ℝ ↦ (x₀ - ω) ^ (-r / 2)) volume 0 x₀ :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hx₀.1.le).mpr
      (IntegrableOn.congr_fun (hint.const_mul ((2 : ℝ) ^ r)) hcongr measurableSet_Ioo)
  have hint_u : IntervalIntegrable (fun u : ℝ ↦ u ^ (-r / 2)) volume (x₀ - x₀) (x₀ - 0) := by
    simpa only [sub_sub_cancel] using (hint_ivl.comp_sub_left x₀).symm
  rw [sub_self, sub_zero, intervalIntegrable_iff_integrableOn_Ioo_of_le hx₀.1.le,
    intervalIntegral.integrableOn_Ioo_rpow_iff hx₀.1] at hint_u
  linarith
/-- Standing-assumption counterexample showing that stretched-exponential tail decay of `ζ`
controls `‖ζ‖_{r, Ω}` (`exists_randomFieldNorm_moment_le_of_weibull_tail`) rather than the swapped
majorant `ψ[p](r)`: on `l = 1` with `μ_0 = P = volume.restrict (0, 1)` and `p = ![1]`, the
moving-singularity random field has `ζ(ω) = 1` for every `ω ∈ (0, 1)` (hence zero tail above `1`),
yet `eFieldMomentMajorant 1 η (ofRealVec p) μ P r = ∞` for every `r ≥ 2`. -/
theorem exists_weibull_tail_randomField_infinite_fieldMomentMajorant :
    let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo 0 1)
    let μ : Fin 1 → Measure ℝ := fun _ ↦ μ₀; let P : Measure ℝ := μ₀; let p : Fin 1 → ℝ := ![1]
    ∃ η : (Fin 1 → ℝ) × ℝ → ℝ,
      IsProbabilityMeasure P ∧ (∀ k, SigmaFinite (μ k)) ∧ (∀ k, IsSeparableMeasure (μ k)) ∧
      (∀ k, NeZero (μ k)) ∧ (∀ k, 1 ≤ p k) ∧ AEStronglyMeasurable η ((Measure.pi μ).prod P) ∧
      (∀ ω ∈ Set.Ioo (0 : ℝ) 1, randomFieldNorm 1 η (ofRealVec p) μ ω = 1) ∧
      (∀ m C₂ u : ℝ, 0 < m → 0 < C₂ → 1 ≤ u →
        P {ω | u < |randomFieldNorm 1 η (ofRealVec p) μ ω|} ≤
          ENNReal.ofReal (Real.exp (- C₂ * u ^ m))) ∧
      (∀ r : ℝ, 2 ≤ r → eFieldMomentMajorant 1 η (ofRealVec p) μ P r = ∞) := by
  dsimp only; let μ₀ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioo 0 1)
  have hprob : IsProbabilityMeasure μ₀ := isProbabilityMeasure_volume_restrict_Ioo_zero_one
  let p : Fin 1 → ℝ := ![1]
  have hp : ∀ k : Fin 1, 1 ≤ p k := fun k ↦ by rw [Subsingleton.elim k 0]; simp [p]
  refine ⟨movingSingularityField, hprob, fun _ ↦ inferInstance,
    fun _ ↦ isSeparableMeasure_volume_restrict_Ioo 0 1, fun _ ↦ inferInstance, hp,
    measurable_movingSingularityField.aestronglyMeasurable,
    fun ω hω ↦ randomFieldNorm_movingSingularityField_eq_one hω,
    fun m C₂ u _ _ hu ↦ ?_, fun r hr ↦ ?_⟩
  · have hempty : {ω : ℝ | u < |randomFieldNorm 1 movingSingularityField
        (ofRealVec p) (fun _ ↦ μ₀) ω|} ∩ Set.Ioo 0 1 = ∅ := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro hlt hω; rw [randomFieldNorm_movingSingularityField_eq_one hω, abs_one] at hlt; linarith
    rw [Measure.restrict_apply' measurableSet_Ioo, hempty, measure_empty]; exact bot_le
  · rw [eFieldMomentMajorant_apply]
    have hp_eq : ofRealVec p = fun _ ↦ 1 := by ext k; rw [Subsingleton.elim k 0]; simp [p]
    have hφ₂_ae : AEStronglyMeasurable
        (fun w : ℝ × ℝ ↦ movingSingularityField (fun _ ↦ w.1, w.2)) (μ₀.prod μ₀) :=
      (measurable_movingSingularityField.comp
        ((measurable_pi_iff.mpr fun _ ↦ measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
    let H : ℝ → ℝ≥0∞ := fun x₀ ↦
      eLpNorm (fun ω ↦ movingSingularityField (fun _ ↦ x₀, ω)) (ENNReal.ofReal r) μ₀
    have hH_meas : AEStronglyMeasurable H μ₀ := hφ₂_ae.eLpNorm_prod_right
    have h_sec : (fun x : Fin 1 → ℝ ↦
        eLpNorm (fun ω ↦ movingSingularityField (x, ω)) (ENNReal.ofReal r) μ₀) =
        fun x ↦ H (x 0) := by
      ext x; dsimp [H]; have hx : (fun _ : Fin 1 ↦ x 0) = x := by ext k; rw [Subsingleton.elim k 0]
      rw [hx]
    rw [h_sec, hp_eq, eAnisotropicNorm_one_const hH_meas 1, eLpNorm_one_eq_lintegral_eNorm hH_meas]
    have hae_top : (fun x₀ ↦ ‖H x₀‖ₑ) =ᵐ[μ₀] fun _ ↦ (∞ : ℝ≥0∞) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x₀ hx₀
      simp only [H, eNorm_eq_self]; exact eLpNorm_movingSingularityField_eq_top hx₀ hr
    rw [lintegral_congr_ae hae_top, lintegral_const, measure_univ, ENNReal.top_mul one_ne_zero]
end WeibullTailAndErratum2

/-! ### 6. One-Dimensional Explicit Integral Inequality (Example 2.2) -/

section Example22
/-- Explicit `l = 1` integral inequality for `1 ≤ p ≤ r`: when the iterated Lebesgue integral of
`|η(x, ω)| ^ r` with outer exponent `p / r` is finite,
`(∫ ω, |lpNorm (η(·, ω)) p μ| ^ r ∂P) ^ (1 / r) ≤ (∫ x, (∫ ω, |η(x, ω)| ^ r ∂P) ^ (p / r) ∂μ) ^
(1 / p)`. -/
theorem rpow_integral_lpNorm_le_rpow_integral {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    {μ : Measure X} [SigmaFinite μ] {P : Measure Ω} [SFinite P]
    {η : X × Ω → ℝ} (hη : AEStronglyMeasurable η (μ.prod P)) {p r : ℝ} (hp : 1 ≤ p) (hpr : p ≤ r)
    (hfin : (∫⁻ x, (∫⁻ ω, ‖η (x, ω)‖ₑ ^ r ∂P) ^ (p / r) ∂μ) < ∞) :
    (∫ ω, |lpNorm (fun x ↦ η (x, ω)) (ENNReal.ofReal p) μ| ^ r ∂P) ^ (1 / r) ≤
      (∫ x, (∫ ω, |η (x, ω)| ^ r ∂P) ^ (p / r) ∂μ) ^ (1 / p) := by
  have hp_pos : 0 < p := zero_lt_one.trans_le hp; have hr_pos : 0 < r := hp_pos.trans_le hpr
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hr0 : ENNReal.ofReal r ≠ 0 := (ENNReal.ofReal_pos.mpr hr_pos).ne'
  let η₁ : (Fin 1 → X) × Ω → ℝ := fun z ↦ η (z.1 0, z.2)
  have hη₁ : AEStronglyMeasurable η₁ ((Measure.pi fun _ : Fin 1 ↦ μ).prod P) :=
    hη.comp_measurePreserving ((measurePreserving_funUnique μ (Fin 1)).prod (.id P))
  let G : X → ℝ≥0∞ := fun x ↦ eLpNorm (fun ω ↦ η (x, ω)) (ENNReal.ofReal r) P
  have hG_meas : AEStronglyMeasurable G μ := hη.eLpNorm_prod_right
  have hG_pow : (fun x ↦ G x ^ p) =ᵐ[μ] fun x ↦ (∫⁻ ω, ‖η (x, ω)‖ₑ ^ r ∂P) ^ (p / r) := by
    filter_upwards [hη.prodMk_left] with x hx
    dsimp [G]; rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hr0 ENNReal.ofReal_ne_top hx,
      ENNReal.toReal_ofReal hr_pos.le, ← ENNReal.rpow_mul, one_div_mul_eq_div]
  have he_maj : eFieldMomentMajorant 1 η₁ (ofRealVec fun _ ↦ p) (fun _ ↦ μ) P r =
      (∫⁻ x, (∫⁻ ω, ‖η (x, ω)‖ₑ ^ r ∂P) ^ (p / r) ∂μ) ^ (1 / p) := by
    rw [eFieldMomentMajorant_apply, ofRealVec_const,
      eAnisotropicNorm_one_const hG_meas (ENNReal.ofReal p),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hG_meas,
      ENNReal.toReal_ofReal hp_pos.le]
    simp only [eNorm_eq_self]; rw [lintegral_congr_ae hG_pow]
  have he_fin : eFieldMomentMajorant 1 η₁ (ofRealVec fun _ ↦ p) (fun _ ↦ μ) P r < ∞ :=
    he_maj ▸ ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.mpr hp_pos.le) hfin.ne
  have hmain := (rpow_integral_abs_randomFieldNorm_le 1 hη₁ (fun _ ↦ hp)
    (maxExp_le_iff.mpr fun _ ↦ hpr) he_fin).2
  have hL_eq : (∫ ω, |randomFieldNorm 1 η₁ (ofRealVec fun _ ↦ p) (fun _ ↦ μ) ω| ^ r ∂P) =
      ∫ ω, |lpNorm (fun x ↦ η (x, ω)) (ENNReal.ofReal p) μ| ^ r ∂P := by
    refine integral_congr_ae ?_; filter_upwards [hη.prodMk_right] with ω hω
    rw [randomFieldNorm_apply, anisotropicNorm_def, ofRealVec_const,
      eAnisotropicNorm_one_const hω (ENNReal.ofReal p), lpNorm]
  have h_ae_x_lt : ∀ᵐ x ∂μ, (∫⁻ ω, ‖η (x, ω)‖ₑ ^ r ∂P) ^ (p / r) < ∞ :=
    ae_lt_top' ((hG_meas.aemeasurable.pow_const p).congr hG_pow) hfin.ne
  have hR_ae : (fun x ↦ (∫ ω, |η (x, ω)| ^ r ∂P) ^ (p / r)) =ᵐ[μ] fun x ↦ (G x ^ p).toReal := by
    filter_upwards [hη.prodMk_left, hG_pow, h_ae_x_lt] with x hx hGp hx_lt
    have h_inner_lt : ∫⁻ ω, ‖η (x, ω)‖ₑ ^ r ∂P < ∞ := lt_top_iff_ne_top.mpr fun htop ↦ by
      rw [htop, ENNReal.top_rpow_of_pos (div_pos hp_pos hr_pos)] at hx_lt; exact lt_irrefl ∞ hx_lt
    have heq_lint : (∫⁻ ω, ENNReal.ofReal (|η (x, ω)| ^ r) ∂P) = ∫⁻ ω, ‖η (x, ω)‖ₑ ^ r ∂P :=
      lintegral_congr fun ω ↦ by
        rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hr_pos.le]
    have hint_x : Integrable (fun ω ↦ |η (x, ω)| ^ r) P :=
      ⟨((continuous_abs.measurable.pow_const r).comp_aemeasurable
        hx.aemeasurable).aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal
          (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r)).mpr (heq_lint.trans_lt
            h_inner_lt)⟩
    have h_ofReal_int : ENNReal.ofReal (∫ ω, |η (x, ω)| ^ r ∂P) = ∫⁻ ω, ‖η (x, ω)‖ₑ ^ r ∂P := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_x
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r), heq_lint]
    have h_toReal_int : ∫ ω, |η (x, ω)| ^ r ∂P = (∫⁻ ω, ‖η (x, ω)‖ₑ ^ r ∂P).toReal := by
      rw [← h_ofReal_int,
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r)]
    rw [h_toReal_int, hGp, ENNReal.toReal_rpow]
  have h_ofReal_ae : (fun x ↦ ENNReal.ofReal ((∫ ω, |η (x, ω)| ^ r ∂P) ^ (p / r))) =ᵐ[μ]
      fun x ↦ (∫⁻ ω, ‖η (x, ω)‖ₑ ^ r ∂P) ^ (p / r) := by
    filter_upwards [hR_ae, hG_pow, h_ae_x_lt] with x hx_eq hGp hx_lt
    rw [hx_eq, hGp, ENNReal.ofReal_toReal hx_lt.ne]
  have h_nonneg_out : ∀ x, 0 ≤ (∫ ω, |η (x, ω)| ^ r ∂P) ^ (p / r) := fun _ ↦
    Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) r) _
  have hR_int : Integrable (fun x ↦ (∫ ω, |η (x, ω)| ^ r ∂P) ^ (p / r)) μ :=
    ⟨((ENNReal.measurable_toReal.comp_aemeasurable
      (hG_meas.aemeasurable.pow_const p)).aestronglyMeasurable).congr hR_ae.symm,
      (hasFiniteIntegral_iff_ofReal (ae_of_all _ h_nonneg_out)).mpr
        ((lintegral_congr_ae h_ofReal_ae).trans_lt hfin)⟩
  have hR_eq : fieldMomentMajorant 1 η₁ (ofRealVec fun _ ↦ p) (fun _ ↦ μ) P r =
      (∫ x, (∫ ω, |η (x, ω)| ^ r ∂P) ^ (p / r) ∂μ) ^ (1 / p) := by
    have hp0_vec : ∀ k : Fin 1, ofRealVec (fun _ : Fin 1 ↦ p) k ≠ 0 := fun _ ↦ hp0
    rw [fieldMomentMajorant_eq_toReal_eFieldMomentMajorant 1 hη₁ hp0_vec he_fin, he_maj,
      ← ENNReal.toReal_rpow]; congr 1
    rw [← lintegral_congr_ae h_ofReal_ae,
      ← ofReal_integral_eq_lintegral_ofReal hR_int (ae_of_all _ h_nonneg_out),
      ENNReal.toReal_ofReal (integral_nonneg h_nonneg_out)]
  rwa [hL_eq, hR_eq] at hmain
end Example22

/-! ### 7. Sharpness via Factorable Random Fields (Section 4, Remarks A and D) -/

section FactorableSharpness
private lemma aestronglyMeasurable_of_lpNorm_eq_one {α 𝕜 : Type*} [MeasurableSpace α]
    [NormedField 𝕜] {μ : Measure α} {f : α → 𝕜} {q : ℝ≥0∞} (hf : lpNorm f q μ = 1) :
    AEStronglyMeasurable f μ :=
  aestronglyMeasurable_of_eLpNorm_ne_top (p := q) fun htop ↦ by
    change (eLpNorm f q μ).toReal = 1 at hf; rw [htop, ENNReal.toReal_top] at hf
    exact zero_ne_one hf
/-- One-dimensional factorable random field identity `‖‖τ(ω) h(x)‖_{p, μ}‖_{r, P} =
‖h‖_{p, μ} ‖τ‖_{r, P} = ‖‖τ(ω) h(x)‖_{r, P}‖_{p, μ}` for measurable factors, requiring no
restriction `r ≥ p`. -/
theorem lpNorm_lpNorm_factorable_eq {X Ω 𝕜 : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    [NormedField 𝕜] {μ : Measure X} {P : Measure Ω} {τ : Ω → 𝕜} {h : X → 𝕜}
    (hτ : AEStronglyMeasurable τ P) (hh : AEStronglyMeasurable h μ) (p r : ℝ) :
    lpNorm (fun ω ↦ lpNorm (fun x ↦ τ ω * h x) (ENNReal.ofReal p) μ) (ENNReal.ofReal r) P =
        lpNorm h (ENNReal.ofReal p) μ * lpNorm τ (ENNReal.ofReal r) P ∧
      lpNorm (fun x ↦ lpNorm (fun ω ↦ τ ω * h x) (ENNReal.ofReal r) P) (ENNReal.ofReal p) μ =
        lpNorm h (ENNReal.ofReal p) μ * lpNorm τ (ENNReal.ofReal r) P := by
  have hL : (fun ω ↦ lpNorm (fun x ↦ τ ω * h x) (ENNReal.ofReal p) μ) =
      lpNorm h (ENNReal.ofReal p) μ • fun ω ↦ ‖τ ω‖ := by
    ext ω; change lpNorm (τ ω • h) (ENNReal.ofReal p) μ = lpNorm h (ENNReal.ofReal p) μ * ‖τ ω‖
    rw [lpNorm_const_smul, coe_nnNorm, mul_comm]
  have hR : (fun x ↦ lpNorm (fun ω ↦ τ ω * h x) (ENNReal.ofReal r) P) =
      lpNorm τ (ENNReal.ofReal r) P • fun x ↦ ‖h x‖ := by
    ext x; have hcomm : (fun ω ↦ τ ω * h x) = h x • τ := by ext ω; exact mul_comm (τ ω) (h x)
    rw [hcomm, lpNorm_const_smul, coe_nnNorm]; exact mul_comm _ _
  refine ⟨?_, ?_⟩
  · rw [hL, lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg lpNorm_nonneg,
      lpNorm_norm hτ (ENNReal.ofReal r)]
  · rw [hR, lpNorm_const_smul, coe_nnNorm, Real.norm_of_nonneg lpNorm_nonneg,
      lpNorm_norm hh (ENNReal.ofReal p), mul_comm]
/-- Unit-norm one-dimensional factorable sharpness: when `‖τ‖_{r, P} = 1` and `‖h‖_{p, μ} = 1`,
both iterated `lpNorm` orders equal `1` without requiring `r ≥ p`. -/
theorem lpNorm_lpNorm_factorable_eq_one {X Ω 𝕜 : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
    [NormedField 𝕜] {μ : Measure X} {P : Measure Ω} {τ : Ω → 𝕜} {h : X → 𝕜} {p r : ℝ}
    (hτ : lpNorm τ (ENNReal.ofReal r) P = 1) (hh : lpNorm h (ENNReal.ofReal p) μ = 1) :
    lpNorm (fun ω ↦ lpNorm (fun x ↦ τ ω * h x) (ENNReal.ofReal p) μ) (ENNReal.ofReal r) P = 1 ∧
      lpNorm (fun x ↦ lpNorm (fun ω ↦ τ ω * h x) (ENNReal.ofReal r) P)
        (ENNReal.ofReal p) μ = 1 := by
  obtain ⟨h1, h2⟩ := lpNorm_lpNorm_factorable_eq (aestronglyMeasurable_of_lpNorm_eq_one hτ)
    (aestronglyMeasurable_of_lpNorm_eq_one hh) p r
  rw [hh, hτ, mul_one] at h1 h2; exact ⟨h1, h2⟩
/-- Multidimensional factorable random field exactness: for `η(x, ω) = τ(ω) * ∏ k, h k (x k)` with
measurable factors `τ` and `h k`, both `lpNorm (randomFieldNorm l η p μ) (ENNReal.ofReal r) P` and
`fieldMomentMajorant l η p μ P r` equal `lpNorm τ (ENNReal.ofReal r) P * ∏ k, lpNorm (h k) (p k)
(μ k)` for arbitrary `p` and `r` (without `r ≥ maxExp p`). -/
theorem lpNorm_randomFieldNorm_factorable_eq (l : ℕ) {X : Fin l → Type*}
    [∀ k, MeasurableSpace (X k)] {Ω 𝕜 : Type*} [MeasurableSpace Ω] [NormedField 𝕜]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)] {P : Measure Ω} {τ : Ω → 𝕜}
    (hτ : AEStronglyMeasurable τ P) {h : ∀ k, X k → 𝕜}
    (hh : ∀ k, AEStronglyMeasurable (h k) (μ k)) (p : Fin l → ℝ≥0∞) (r : ℝ) :
    let η : (∀ k, X k) × Ω → 𝕜 := fun z ↦ τ z.2 * ∏ k, h k (z.1 k)
    lpNorm (randomFieldNorm l η p μ) (ENNReal.ofReal r) P = fieldMomentMajorant l η p μ P r ∧
      fieldMomentMajorant l η p μ P r =
        lpNorm τ (ENNReal.ofReal r) P * ∏ k, lpNorm (h k) (p k) (μ k) := by
  dsimp only; let H : (∀ k, X k) → 𝕜 := fun x ↦ ∏ k, h k (x k)
  have hH_meas : AEStronglyMeasurable H (Measure.pi μ) :=
    Finset.univ.aestronglyMeasurable_fun_prod fun k _ ↦
      (hh k).comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval μ k)
  have hζ : randomFieldNorm l (fun z : (∀ k, X k) × Ω ↦ τ z.2 * ∏ k, h k (z.1 k)) p μ =
      (∏ k, lpNorm (h k) (p k) (μ k)) • fun ω ↦ ‖τ ω‖ := by
    ext ω; rw [randomFieldNorm_apply]
    change anisotropicNorm l (τ ω • H) p μ = (∏ k, lpNorm (h k) (p k) (μ k)) * ‖τ ω‖
    rw [anisotropicNorm_const_smul l (τ ω) hH_meas p, anisotropicNorm_prod l hh p, mul_comm]
  have hψ_sec : (fun x : ∀ k, X k ↦
      lpNorm (fun ω ↦ τ ω * ∏ k, h k (x k)) (ENNReal.ofReal r) P) =
      lpNorm τ (ENNReal.ofReal r) P • fun x ↦ ∏ k, ‖h k (x k)‖ := by
    ext x; have hcomm : (fun ω ↦ τ ω * ∏ k, h k (x k)) = (∏ k, h k (x k)) • τ := by
      ext ω; exact mul_comm (τ ω) _
    rw [hcomm, lpNorm_const_smul, coe_nnNorm, norm_prod]; exact mul_comm _ _
  have hh_norm : ∀ k, AEStronglyMeasurable (fun x_k ↦ ‖h k x_k‖) (μ k) := fun k ↦ (hh k).norm
  have hH_norm_meas : AEStronglyMeasurable (fun x : ∀ k, X k ↦ ∏ k, ‖h k (x k)‖) (Measure.pi μ) :=
    Finset.univ.aestronglyMeasurable_fun_prod fun k _ ↦
      (hh_norm k).comp_quasiMeasurePreserving (Measure.quasiMeasurePreserving_eval μ k)
  have hψ : fieldMomentMajorant l (fun z : (∀ k, X k) × Ω ↦ τ z.2 * ∏ k, h k (z.1 k)) p μ P r =
      lpNorm τ (ENNReal.ofReal r) P * ∏ k, lpNorm (h k) (p k) (μ k) := by
    rw [fieldMomentMajorant_apply, hψ_sec,
      anisotropicNorm_const_smul l (lpNorm τ (ENNReal.ofReal r) P) hH_norm_meas p,
      Real.norm_of_nonneg lpNorm_nonneg, anisotropicNorm_prod l hh_norm p]
    congr 1; exact Finset.prod_congr rfl fun k _ ↦ lpNorm_norm (hh k) (p k)
  have hL : lpNorm (randomFieldNorm l
      (fun z : (∀ k, X k) × Ω ↦ τ z.2 * ∏ k, h k (z.1 k)) p μ) (ENNReal.ofReal r) P =
      lpNorm τ (ENNReal.ofReal r) P * ∏ k, lpNorm (h k) (p k) (μ k) := by
    rw [hζ, lpNorm_const_smul, coe_nnNorm,
      Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ ↦ lpNorm_nonneg),
      lpNorm_norm hτ (ENNReal.ofReal r), mul_comm]
  exact ⟨hL.trans hψ.symm, hψ⟩
/-- `MemLp` multidimensional factorable random field sharpness: when `τ ∈ L^r(P)` and
`h k ∈ L^{p_k}(μ_k)` for all `k`, the extended section moment majorant is finite,
`randomFieldNorm` belongs to `L^r(P)`, and exact equality holds in the moment bound without
requiring `r ≥ maxExp p`. -/
theorem memLp_randomFieldNorm_factorable (l : ℕ) {X : Fin l → Type*} [∀ k, MeasurableSpace (X k)]
    {Ω 𝕜 : Type*} [MeasurableSpace Ω] [NormedField 𝕜] {μ : ∀ k, Measure (X k)}
    [∀ k, SigmaFinite (μ k)] {P : Measure Ω} {τ : Ω → 𝕜} {h : ∀ k, X k → 𝕜}
    {p : Fin l → ℝ} {r : ℝ} (hτ : MemLp τ (ENNReal.ofReal r) P)
    (hh : ∀ k, MemLp (h k) (ENNReal.ofReal (p k)) (μ k)) :
    let η : (∀ k, X k) × Ω → 𝕜 := fun z ↦ τ z.2 * ∏ k, h k (z.1 k)
    eFieldMomentMajorant l η (ofRealVec p) μ P r < ∞ ∧
      MemLp (randomFieldNorm l η (ofRealVec p) μ) (ENNReal.ofReal r) P ∧
      lpNorm (randomFieldNorm l η (ofRealVec p) μ) (ENNReal.ofReal r) P =
        fieldMomentMajorant l η (ofRealVec p) μ P r ∧
      fieldMomentMajorant l η (ofRealVec p) μ P r =
        lpNorm τ (ENNReal.ofReal r) P * ∏ k, lpNorm (h k) (ENNReal.ofReal (p k)) (μ k) := by
  dsimp only; let η : (∀ k, X k) × Ω → 𝕜 := fun z ↦ τ z.2 * ∏ k, h k (z.1 k)
  have hh_meas : ∀ k, AEStronglyMeasurable (h k) (μ k) := fun k ↦ (hh k).aestronglyMeasurable
  have hH_mem : MemAnisotropicLp l (fun x ↦ ∏ k, h k (x k)) (ofRealVec p) μ :=
    MemAnisotropicLp.prod l hh
  have he_maj : eFieldMomentMajorant l η (ofRealVec p) μ P r =
      eLpNorm τ (ENNReal.ofReal r) P * ∏ k, eLpNorm (h k) (ENNReal.ofReal (p k)) (μ k) := by
    rw [eFieldMomentMajorant_apply]
    have hsec : (fun x : ∀ k, X k ↦ eLpNorm (fun ω ↦ η (x, ω)) (ENNReal.ofReal r) P) =
        fun x ↦ eLpNorm τ (ENNReal.ofReal r) P * ‖∏ k, h k (x k)‖ₑ := by
      ext x; have hcomm : (fun ω ↦ η (x, ω)) = (∏ k, h k (x k)) • τ := by ext ω; exact mul_comm _ _
      rw [hcomm, eLpNorm_const_smul, mul_comm]
    rw [hsec, eAnisotropicNorm_ennreal_const_mul l _
      hH_mem.aestronglyMeasurable.eNorm.aestronglyMeasurable, eAnisotropicNorm_enorm,
      eAnisotropicNorm_prod l hh_meas (ofRealVec p)]; rfl
  have he_lt : eFieldMomentMajorant l η (ofRealVec p) μ P r < ∞ :=
    he_maj ▸ ENNReal.mul_lt_top hτ (ENNReal.prod_lt_top fun k _ ↦ hh k)
  have hζ_mem : MemLp (randomFieldNorm l η (ofRealVec p) μ) (ENNReal.ofReal r) P := by
    have hζ_eq : randomFieldNorm l η (ofRealVec p) μ =
        (∏ k, lpNorm (h k) (ENNReal.ofReal (p k)) (μ k)) • fun ω ↦ ‖τ ω‖ := by
      ext ω; rw [randomFieldNorm_apply]
      change anisotropicNorm l (τ ω • fun x ↦ ∏ k, h k (x k)) (ofRealVec p) μ = _
      rw [anisotropicNorm_const_smul l (τ ω) hH_mem.aestronglyMeasurable (ofRealVec p),
        anisotropicNorm_prod l hh_meas (ofRealVec p), mul_comm]; rfl
    rw [hζ_eq]; exact hτ.norm.const_smul _
  obtain ⟨heq1, heq2⟩ := lpNorm_randomFieldNorm_factorable_eq l hτ.aestronglyMeasurable hh_meas
    (ofRealVec p) r
  exact ⟨he_lt, hζ_mem, heq1, heq2⟩
/-- One-dimensional `randomFieldNorm` / `fieldMomentMajorant` unit-norm factorable sharpness: when
`lpNorm τ (ENNReal.ofReal r) P = 1` and `lpNorm h (ENNReal.ofReal p) μ = 1`, both
`lpNorm (randomFieldNorm 1 ...)` and `fieldMomentMajorant 1 ...` equal `1` without requiring
`r ≥ p`. -/
theorem lpNorm_randomFieldNorm_one_factorable_eq_one {X Ω 𝕜 : Type*} [MeasurableSpace X]
    [MeasurableSpace Ω] [NormedField 𝕜] {μ : Measure X} [SigmaFinite μ] {P : Measure Ω}
    {τ : Ω → 𝕜} {h : X → 𝕜} {p r : ℝ} (hτ : lpNorm τ (ENNReal.ofReal r) P = 1)
    (hh : lpNorm h (ENNReal.ofReal p) μ = 1) :
    let η : (Fin 1 → X) × Ω → 𝕜 := fun z ↦ τ z.2 * h (z.1 0)
    lpNorm (randomFieldNorm 1 η (ofRealVec ![p]) (fun _ ↦ μ)) (ENNReal.ofReal r) P = 1 ∧
      fieldMomentMajorant 1 η (ofRealVec ![p]) (fun _ ↦ μ) P r = 1 := by
  dsimp only; obtain ⟨h1, h2⟩ := lpNorm_randomFieldNorm_factorable_eq 1
    (aestronglyMeasurable_of_lpNorm_eq_one hτ) (h := fun _ : Fin 1 ↦ h)
    (fun _ ↦ aestronglyMeasurable_of_lpNorm_eq_one hh) (ofRealVec ![p]) r
  have h_eta : (fun z : (Fin 1 → X) × Ω ↦ τ z.2 * ∏ k : Fin 1, h (z.1 k)) =
      fun z ↦ τ z.2 * h (z.1 0) := by ext z; simp
  rw [h_eta] at h1 h2
  simp only [Fin.prod_univ_one, ofRealVec_apply, Matrix.cons_val_zero, hτ, hh, mul_one] at h2
  exact ⟨h1.trans h2, h2⟩
end FactorableSharpness
end Papers.arxiv_2110_03430
end
