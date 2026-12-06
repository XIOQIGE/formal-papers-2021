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

public import Papers.arxiv_2110_03430.AnisotropicLp

import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Deterministic and Random Linear Integral Operators in Mixed Lebesgue–Riesz Spaces

This module formalizes the foundational Section 3 operator infrastructure of Formica, Ostrovsky,
and Sirota (`arXiv:2110.03430v1`) under standard Lean axioms: deterministic linear integral
operators between mixed (anisotropic) Lebesgue–Riesz spaces and the anisotropic
Kantorovich–Akilov norm bound, random linear integral operators $U[g](x, \omega)$, the exponent
threshold $A$, the kernel moment majorant $\theta_{p, r}(s)$, pathwise anisotropic finiteness,
and $L^s(\Omega)$ moment estimates for $\|U[g](\cdot, \omega)\|_{r, X}$.

## Main declarations

* `Papers.arxiv_2110_03430.detIntegralOp`,
  `Papers.arxiv_2110_03430.eDetKernelNorm`,
  `Papers.arxiv_2110_03430.detKernelNorm`,
  `Papers.arxiv_2110_03430.eAnisotropicNorm_detIntegralOp_le`,
  `Papers.arxiv_2110_03430.anisotropicNorm_detIntegralOp_le`,
  `Papers.arxiv_2110_03430.detIntegralLinearMap`:
  deterministic linear integral operator $V[g](x) = \int_Y V(x, y) g(y) \, \nu(dy)$, mixed
  kernel norm, and the anisotropic Kantorovich–Akilov boundedness theorem.
* `Papers.arxiv_2110_03430.randomIntegralOp`,
  `Papers.arxiv_2110_03430.operatorExpBound`,
  `Papers.arxiv_2110_03430.eOperatorMomentMajorant`,
  `Papers.arxiv_2110_03430.operatorMomentMajorant`,
  `Papers.arxiv_2110_03430.eLpNorm_eDetKernelNorm_le_eOperatorMomentMajorant`,
  `Papers.arxiv_2110_03430.ae_memAnisotropicLp_randomIntegralOp`,
  `Papers.arxiv_2110_03430.eLpNorm_eAnisotropicNorm_randomIntegralOp_le`,
  `Papers.arxiv_2110_03430.lpNorm_anisotropicNorm_randomIntegralOp_le`:
  random linear integral operator $U[g](x) = \int_Y K(x, y, \omega) g(y) \, \nu(dy)$,
  exponent threshold $A$, majorant $\theta_{p, r}(s)$, pathwise finiteness, and moment bounds.

* `Papers.arxiv_2110_03430.operatorMomentMajorant_le_of_factorization_ae`,
  `Papers.arxiv_2110_03430.operatorMomentMajorant_le_of_factorization`:
  Example 3.1 factorized random-kernel majorant bounds
  $|K(x, y, \omega)| \le K_0(x, y) \tau(\omega)$.

## Source correspondence

* `main.tex`, Section 3 (lines 370–477 and 489–511).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2110_03430

open scoped Papers.arxiv_2110_03430

/-! ### 1. Deterministic Linear Integral Operators and Kantorovich–Akilov Bound -/
section DeterministicOperator

/-- Deterministic linear integral operator `V[g](x) = ∫ y, V (x, y) * g y ∂Measure.pi ν`. -/
def detIntegralOp (d : ℕ) {α : Type*} {Y : Fin d → Type*} [∀ j, MeasurableSpace (Y j)]
    (ν : ∀ j, Measure (Y j)) (V : α × (∀ j, Y j) → ℝ) (g : (∀ j, Y j) → ℝ) (x : α) : ℝ :=
  ∫ y, V (x, y) * g y ∂Measure.pi ν

theorem detIntegralOp_def (d : ℕ) {α : Type*} {Y : Fin d → Type*} [∀ j, MeasurableSpace (Y j)]
    (ν : ∀ j, Measure (Y j)) (V : α × (∀ j, Y j) → ℝ) (g : (∀ j, Y j) → ℝ) (x : α) :
    detIntegralOp d ν V g x = ∫ y, V (x, y) * g y ∂Measure.pi ν := rfl

@[simp]
theorem detIntegralOp_zero_right (d : ℕ) {α : Type*} {Y : Fin d → Type*}
    [∀ j, MeasurableSpace (Y j)] (ν : ∀ j, Measure (Y j)) (V : α × (∀ j, Y j) → ℝ) :
    detIntegralOp d ν V 0 = 0 := by
  ext x
  simp [detIntegralOp_def]

theorem detIntegralOp_smul_right (d : ℕ) {α : Type*} {Y : Fin d → Type*}
    [∀ j, MeasurableSpace (Y j)] (ν : ∀ j, Measure (Y j)) (V : α × (∀ j, Y j) → ℝ)
    (c : ℝ) (g : (∀ j, Y j) → ℝ) (x : α) :
    detIntegralOp d ν V (c • g) x = c * detIntegralOp d ν V g x := by
  simp only [detIntegralOp_def, Pi.smul_apply, smul_eq_mul,
    show ∀ y, V (x, y) * (c * g y) = c * (V (x, y) * g y) from fun y ↦ by ring,
    integral_const_mul]

theorem detIntegralOp_add_right (d : ℕ) {α : Type*} {Y : Fin d → Type*}
    [∀ j, MeasurableSpace (Y j)] (ν : ∀ j, Measure (Y j)) {V : α × (∀ j, Y j) → ℝ}
    {g₁ g₂ : (∀ j, Y j) → ℝ} {x : α}
    (hg₁ : Integrable (fun y ↦ V (x, y) * g₁ y) (Measure.pi ν))
    (hg₂ : Integrable (fun y ↦ V (x, y) * g₂ y) (Measure.pi ν)) :
    detIntegralOp d ν V (g₁ + g₂) x =
      detIntegralOp d ν V g₁ x + detIntegralOp d ν V g₂ x := by
  simp only [detIntegralOp_def, Pi.add_apply, mul_add]
  exact integral_add hg₁ hg₂

/-- Extended mixed kernel norm `‖ x ↦ ‖V(x, ·)‖_{q, Y} ‖_{r, X}` of `V : X × Y → ε`. -/
def eDetKernelNorm (l d : ℕ) {X : Fin l → Type*} {Y : Fin d → Type*}
    [∀ k, MeasurableSpace (X k)] [∀ j, MeasurableSpace (Y j)]
    {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    (V : (∀ k, X k) × (∀ j, Y j) → ε) (q : Fin d → ℝ≥0∞) (r : Fin l → ℝ≥0∞)
    (ν : ∀ j, Measure (Y j)) (μ : ∀ k, Measure (X k)) : ℝ≥0∞ :=
  eAnisotropicNorm l (fun x ↦ eAnisotropicNorm d (fun y ↦ V (x, y)) q ν) r μ

theorem eDetKernelNorm_def (l d : ℕ) {X : Fin l → Type*} {Y : Fin d → Type*}
    [∀ k, MeasurableSpace (X k)] [∀ j, MeasurableSpace (Y j)]
    {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    (V : (∀ k, X k) × (∀ j, Y j) → ε) (q : Fin d → ℝ≥0∞) (r : Fin l → ℝ≥0∞)
    (ν : ∀ j, Measure (Y j)) (μ : ∀ k, Measure (X k)) :
    eDetKernelNorm l d V q r ν μ =
      eAnisotropicNorm l (fun x ↦ eAnisotropicNorm d (fun y ↦ V (x, y)) q ν) r μ := rfl

/-- Real-valued mixed kernel norm `(eDetKernelNorm l d V q r ν μ).toReal`. -/
def detKernelNorm (l d : ℕ) {X : Fin l → Type*} {Y : Fin d → Type*}
    [∀ k, MeasurableSpace (X k)] [∀ j, MeasurableSpace (Y j)]
    {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    (V : (∀ k, X k) × (∀ j, Y j) → ε) (q : Fin d → ℝ≥0∞) (r : Fin l → ℝ≥0∞)
    (ν : ∀ j, Measure (Y j)) (μ : ∀ k, Measure (X k)) : ℝ :=
  (eDetKernelNorm l d V q r ν μ).toReal

theorem detKernelNorm_def (l d : ℕ) {X : Fin l → Type*} {Y : Fin d → Type*}
    [∀ k, MeasurableSpace (X k)] [∀ j, MeasurableSpace (Y j)]
    {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    (V : (∀ k, X k) × (∀ j, Y j) → ε) (q : Fin d → ℝ≥0∞) (r : Fin l → ℝ≥0∞)
    (ν : ∀ j, Measure (Y j)) (μ : ∀ k, Measure (X k)) :
    detKernelNorm l d V q r ν μ = (eDetKernelNorm l d V q r ν μ).toReal := rfl

@[simp]
theorem detKernelNorm_nonneg (l d : ℕ) {X : Fin l → Type*} {Y : Fin d → Type*}
    [∀ k, MeasurableSpace (X k)] [∀ j, MeasurableSpace (Y j)]
    {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    (V : (∀ k, X k) × (∀ j, Y j) → ε) (q : Fin d → ℝ≥0∞) (r : Fin l → ℝ≥0∞)
    (ν : ∀ j, Measure (Y j)) (μ : ∀ k, Measure (X k)) :
    0 ≤ detKernelNorm l d V q r ν μ :=
  ENNReal.toReal_nonneg

@[simp]
theorem eDetKernelNorm_enorm (l d : ℕ) {X : Fin l → Type*} {Y : Fin d → Type*}
    [∀ k, MeasurableSpace (X k)] [∀ j, MeasurableSpace (Y j)]
    {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    (V : (∀ k, X k) × (∀ j, Y j) → ε) (q : Fin d → ℝ≥0∞) (r : Fin l → ℝ≥0∞)
    (ν : ∀ j, Measure (Y j)) (μ : ∀ k, Measure (X k)) :
    eDetKernelNorm l d (fun xy ↦ ‖V xy‖ₑ) q r ν μ = eDetKernelNorm l d V q r ν μ := by
  simp only [eDetKernelNorm_def, eAnisotropicNorm_enorm]

theorem eDetKernelNorm_congr_ae (l d : ℕ) {X : Fin l → Type*} {Y : Fin d → Type*}
    [∀ k, MeasurableSpace (X k)] [∀ j, MeasurableSpace (Y j)]
    {ε : Type*} [TopologicalSpace ε] [ENorm ε]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {ν : ∀ j, Measure (Y j)} [∀ j, SigmaFinite (ν j)]
    {V₁ V₂ : (∀ k, X k) × (∀ j, Y j) → ε}
    (hV : V₁ =ᵐ[(Measure.pi μ).prod (Measure.pi ν)] V₂)
    (q : Fin d → ℝ≥0∞) (r : Fin l → ℝ≥0∞) :
    eDetKernelNorm l d V₁ q r ν μ = eDetKernelNorm l d V₂ q r ν μ := by
  rw [eDetKernelNorm_def, eDetKernelNorm_def]
  refine eAnisotropicNorm_congr_ae l ?_ r
  filter_upwards [Measure.ae_ae_of_ae_prod hV] with x hx
  exact eAnisotropicNorm_congr_ae d hx q

theorem eDetKernelNorm_mono_enorm_ae (l d : ℕ) {X : Fin l → Type*} {Y : Fin d → Type*}
    [∀ k, MeasurableSpace (X k)] [∀ j, MeasurableSpace (Y j)]
    {ε ε' : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    [TopologicalSpace ε'] [ENorm ε']
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {ν : ∀ j, Measure (Y j)} [∀ j, SigmaFinite (ν j)]
    {V₁ : (∀ k, X k) × (∀ j, Y j) → ε} {V₂ : (∀ k, X k) × (∀ j, Y j) → ε'}
    (hV₁ : AEStronglyMeasurable V₁ ((Measure.pi μ).prod (Measure.pi ν)))
    (hle : ∀ᵐ w ∂((Measure.pi μ).prod (Measure.pi ν)), ‖V₁ w‖ₑ ≤ ‖V₂ w‖ₑ)
    (q : Fin d → ℝ≥0∞) (r : Fin l → ℝ≥0∞) :
    eDetKernelNorm l d V₁ q r ν μ ≤ eDetKernelNorm l d V₂ q r ν μ := by
  rw [eDetKernelNorm_def, eDetKernelNorm_def]
  refine eAnisotropicNorm_mono_enorm_ae l
    (aestronglyMeasurable_eAnisotropicNorm_prod_right d hV₁ q) ?_ r
  filter_upwards [hV₁.prodMk_left, Measure.ae_ae_of_ae_prod hle] with x hx_meas hx_le
  simp only [eNorm_eq_self]
  exact eAnisotropicNorm_mono_enorm_ae d hx_meas hx_le q

/-- Identification of `detKernelNorm` with the iterated real seminorm
`anisotropicNorm l (fun x ↦ anisotropicNorm d (fun y ↦ V (x, y)) q ν) r μ` when finite and
`∀ k, r k ≠ 0`. -/
theorem detKernelNorm_eq_anisotropicNorm_anisotropicNorm (l d : ℕ) {X : Fin l → Type*}
    {Y : Fin d → Type*} [∀ k, MeasurableSpace (X k)] [∀ j, MeasurableSpace (Y j)]
    {ε : Type*} [TopologicalSpace ε] [ContinuousENorm ε]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {ν : ∀ j, Measure (Y j)} [∀ j, SigmaFinite (ν j)]
    {V : (∀ k, X k) × (∀ j, Y j) → ε}
    (hV : AEStronglyMeasurable V ((Measure.pi μ).prod (Measure.pi ν)))
    (q : Fin d → ℝ≥0∞) {r : Fin l → ℝ≥0∞} (hr0 : ∀ k, r k ≠ 0)
    (hfin : eDetKernelNorm l d V q r ν μ < ∞) :
    detKernelNorm l d V q r ν μ =
      anisotropicNorm l (fun x ↦ anisotropicNorm d (fun y ↦ V (x, y)) q ν) r μ := by
  have hmeas_e := aestronglyMeasurable_eAnisotropicNorm_prod_right d hV q
  have h_ae_lt : ∀ᵐ x ∂Measure.pi μ, eAnisotropicNorm d (fun y ↦ V (x, y)) q ν < ∞ :=
    ae_lt_top_of_eAnisotropicNorm_lt_top l hmeas_e.aemeasurable hr0 hfin
  have heq : eAnisotropicNorm l (fun x ↦ anisotropicNorm d (fun y ↦ V (x, y)) q ν) r μ =
      eDetKernelNorm l d V q r ν μ := by
    rw [← eAnisotropicNorm_enorm l _ r μ, eDetKernelNorm_def]
    refine eAnisotropicNorm_congr_ae l ?_ r
    filter_upwards [h_ae_lt] with x hx
    simp only [anisotropicNorm_def, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hx.ne]
  rw [detKernelNorm_def, anisotropicNorm_def, heq]

/-- **Extended anisotropic Kantorovich–Akilov bound**: for conjugate exponent vectors `p, q` and
any `r : Fin l → ℝ≥0∞`,
`‖detIntegralOp d ν V g‖_{r, X} ≤ eDetKernelNorm l d V q r ν μ * ‖g‖_{p, Y}`. -/
theorem eAnisotropicNorm_detIntegralOp_le (l d : ℕ) {X : Fin l → Type*} {Y : Fin d → Type*}
    [∀ k, MeasurableSpace (X k)] [∀ j, MeasurableSpace (Y j)]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {ν : ∀ j, Measure (Y j)} [∀ j, SigmaFinite (ν j)]
    {p q : Fin d → ℝ≥0∞} [∀ j, ENNReal.HolderConjugate (p j) (q j)]
    (r : Fin l → ℝ≥0∞)
    {V : (∀ k, X k) × (∀ j, Y j) → ℝ}
    (hV : AEStronglyMeasurable V ((Measure.pi μ).prod (Measure.pi ν)))
    {g : (∀ j, Y j) → ℝ} (hg : AEStronglyMeasurable g (Measure.pi ν)) :
    eAnisotropicNorm l (detIntegralOp d ν V g) r μ ≤
      eDetKernelNorm l d V q r ν μ * eAnisotropicNorm d g p ν := by
  have hVg : AEStronglyMeasurable (fun w : (∀ k, X k) × (∀ j, Y j) ↦ V w * g w.2)
      ((Measure.pi μ).prod (Measure.pi ν)) :=
    hV.mul (hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hmeas_det : AEStronglyMeasurable (detIntegralOp d ν V g) (Measure.pi μ) :=
    hVg.integral_prod_right'
  have hpt : ∀ᵐ x ∂Measure.pi μ,
      ‖detIntegralOp d ν V g x‖ₑ ≤
        eAnisotropicNorm d (fun y ↦ V (x, y)) q ν * eAnisotropicNorm d g p ν := by
    filter_upwards [hV.prodMk_left] with x hx
    calc ‖detIntegralOp d ν V g x‖ₑ
        = ‖∫ y, V (x, y) * g y ∂Measure.pi ν‖ₑ := rfl
      _ ≤ ∫⁻ y, ‖V (x, y) * g y‖ₑ ∂Measure.pi ν := eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ y, ‖V (x, y)‖ₑ * ‖g y‖ₑ ∂Measure.pi ν := by
          simp only [eNorm_mul]
      _ ≤ eAnisotropicNorm d (fun y ↦ V (x, y)) q ν * eAnisotropicNorm d g p ν :=
          lintegral_mul_le_eAnisotropicNorm_mul d hx hg
  calc eAnisotropicNorm l (detIntegralOp d ν V g) r μ
      ≤ eAnisotropicNorm l
          (fun x ↦ eAnisotropicNorm d (fun y ↦ V (x, y)) q ν * eAnisotropicNorm d g p ν)
          r μ := eAnisotropicNorm_mono_enorm_ae l hmeas_det hpt r
    _ = eAnisotropicNorm l
          (fun x ↦ eAnisotropicNorm d g p ν * eAnisotropicNorm d (fun y ↦ V (x, y)) q ν)
          r μ := by
          simp_rw [mul_comm _ (eAnisotropicNorm d g p ν)]
    _ = eAnisotropicNorm d g p ν * eDetKernelNorm l d V q r ν μ :=
          eAnisotropicNorm_ennreal_const_mul l (eAnisotropicNorm d g p ν)
            (aestronglyMeasurable_eAnisotropicNorm_prod_right d hV q) r
    _ = eDetKernelNorm l d V q r ν μ * eAnisotropicNorm d g p ν := mul_comm _ _

/-- Real-exponent specialization of `eAnisotropicNorm_detIntegralOp_le`. -/
theorem eAnisotropicNorm_detIntegralOp_le_ofReal (l d : ℕ) {X : Fin l → Type*} {Y : Fin d → Type*}
    [∀ k, MeasurableSpace (X k)] [∀ j, MeasurableSpace (Y j)]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {ν : ∀ j, Measure (Y j)} [∀ j, SigmaFinite (ν j)]
    {p q : Fin d → ℝ} (hpq : ∀ j, (p j).HolderConjugate (q j))
    (r : Fin l → ℝ≥0∞)
    {V : (∀ k, X k) × (∀ j, Y j) → ℝ}
    (hV : AEStronglyMeasurable V ((Measure.pi μ).prod (Measure.pi ν)))
    {g : (∀ j, Y j) → ℝ} (hg : AEStronglyMeasurable g (Measure.pi ν)) :
    eAnisotropicNorm l (detIntegralOp d ν V g) r μ ≤
      eDetKernelNorm l d V (ofRealVec q) r ν μ * eAnisotropicNorm d g (ofRealVec p) ν := by
  let _ : ∀ j : Fin d, ENNReal.HolderConjugate (ofRealVec p j) (ofRealVec q j) :=
    fun j ↦ holderConjugate_ofReal (hpq j)
  exact eAnisotropicNorm_detIntegralOp_le l d r hV hg

/-- Almost-everywhere integrability of `y ↦ V (x, y) * g y` when `eDetKernelNorm < ∞` and
`g ∈ L(p, Y)` (guarding the Bochner integral in `detIntegralOp`). -/
theorem ae_integrable_detIntegralOp_integrand (l d : ℕ) {X : Fin l → Type*} {Y : Fin d → Type*}
    [∀ k, MeasurableSpace (X k)] [∀ j, MeasurableSpace (Y j)]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {ν : ∀ j, Measure (Y j)} [∀ j, SigmaFinite (ν j)]
    {p q : Fin d → ℝ≥0∞} [∀ j, ENNReal.HolderConjugate (p j) (q j)]
    {r : Fin l → ℝ≥0∞} (hr0 : ∀ k, r k ≠ 0)
    {V : (∀ k, X k) × (∀ j, Y j) → ℝ}
    (hV : AEStronglyMeasurable V ((Measure.pi μ).prod (Measure.pi ν)))
    (hV_fin : eDetKernelNorm l d V q r ν μ < ∞)
    {g : (∀ j, Y j) → ℝ} (hg : MemAnisotropicLp d g p ν) :
    ∀ᵐ x ∂Measure.pi μ, Integrable (fun y ↦ V (x, y) * g y) (Measure.pi ν) := by
  have hmeas_e := aestronglyMeasurable_eAnisotropicNorm_prod_right d hV q
  have hx_fin : ∀ᵐ x ∂Measure.pi μ, eAnisotropicNorm d (fun y ↦ V (x, y)) q ν < ∞ :=
    ae_lt_top_of_eAnisotropicNorm_lt_top l hmeas_e.aemeasurable hr0 hV_fin
  filter_upwards [hV.prodMk_left, hx_fin] with x hx_meas hx_norm
  have hmemVx : MemAnisotropicLp d (fun y ↦ V (x, y)) q ν := ⟨hx_meas, hx_norm⟩
  exact hmemVx.integrable_mul hg

/-- **Deterministic Anisotropic Kantorovich–Akilov Bound**:
Under conjugate exponents `∀ j, (p j).HolderConjugate (q j)`, `∀ k, 1 ≤ r k`, a.e. strongly
measurable kernel `V` with finite kernel norm
`eDetKernelNorm l d V (ofRealVec q) (ofRealVec r) ν μ < ∞`, and `g ∈ L(p, Y)`:
1) `y ↦ V (x, y) * g y` is integrable for `μ`-a.e. `x`,
2) `detIntegralOp d ν V g ∈ L(r, X)`, and
3) `‖detIntegralOp d ν V g‖_{r, X} ≤ detKernelNorm l d V (ofRealVec q) (ofRealVec r) ν μ *
   ‖g‖_{p, Y}`. -/
theorem anisotropicNorm_detIntegralOp_le (l d : ℕ) {X : Fin l → Type*} {Y : Fin d → Type*}
    [∀ k, MeasurableSpace (X k)] [∀ j, MeasurableSpace (Y j)]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {ν : ∀ j, Measure (Y j)} [∀ j, SigmaFinite (ν j)]
    {p q : Fin d → ℝ} (hpq : ∀ j, (p j).HolderConjugate (q j))
    {r : Fin l → ℝ} (hr : ∀ k, 1 ≤ r k)
    {V : (∀ k, X k) × (∀ j, Y j) → ℝ}
    (hV : AEStronglyMeasurable V ((Measure.pi μ).prod (Measure.pi ν)))
    (hV_fin : eDetKernelNorm l d V (ofRealVec q) (ofRealVec r) ν μ < ∞)
    {g : (∀ j, Y j) → ℝ} (hg : MemAnisotropicLp d g (ofRealVec p) ν) :
    (∀ᵐ x ∂Measure.pi μ, Integrable (fun y ↦ V (x, y) * g y) (Measure.pi ν)) ∧
      MemAnisotropicLp l (detIntegralOp d ν V g) (ofRealVec r) μ ∧
      anisotropicNorm l (detIntegralOp d ν V g) (ofRealVec r) μ ≤
        detKernelNorm l d V (ofRealVec q) (ofRealVec r) ν μ *
          anisotropicNorm d g (ofRealVec p) ν := by
  let _ : ∀ j : Fin d, ENNReal.HolderConjugate (ofRealVec p j) (ofRealVec q j) :=
    fun j ↦ holderConjugate_ofReal (hpq j)
  have hr0 : ∀ k, ofRealVec r k ≠ 0 :=
    ofRealVec_ne_zero (fun k ↦ zero_lt_one.trans_le (hr k))
  have hint : ∀ᵐ x ∂Measure.pi μ, Integrable (fun y ↦ V (x, y) * g y) (Measure.pi ν) :=
    ae_integrable_detIntegralOp_integrand l d hr0 hV hV_fin hg
  have hVg : AEStronglyMeasurable (fun w : (∀ k, X k) × (∀ j, Y j) ↦ V w * g w.2)
      ((Measure.pi μ).prod (Measure.pi ν)) :=
    hV.mul (hg.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hmeas_det : AEStronglyMeasurable (detIntegralOp d ν V g) (Measure.pi μ) :=
    hVg.integral_prod_right'
  have hbound := eAnisotropicNorm_detIntegralOp_le_ofReal l d hpq (ofRealVec r) hV hg.1
  have hmem : MemAnisotropicLp l (detIntegralOp d ν V g) (ofRealVec r) μ :=
    ⟨hmeas_det, hbound.trans_lt (ENNReal.mul_lt_top hV_fin hg.2)⟩
  have hreal : anisotropicNorm l (detIntegralOp d ν V g) (ofRealVec r) μ ≤
      detKernelNorm l d V (ofRealVec q) (ofRealVec r) ν μ *
        anisotropicNorm d g (ofRealVec p) ν := by
    rw [anisotropicNorm_def, detKernelNorm_def, anisotropicNorm_def, ← ENNReal.toReal_mul]
    exact ENNReal.toReal_mono (ENNReal.mul_ne_top hV_fin.ne hg.2.ne) hbound
  exact ⟨hint, hmem, hreal⟩

/-- Bundled `ℝ`-linear map realizing the deterministic integral operator `detIntegralOp d ν V` as
a linear operator `L(p, Y) →ₗ[ℝ] L(r, X)` between `anisotropicLpSubmodule` spaces, when
`∀ x, MemAnisotropicLp d (fun y ↦ V (x, y)) (ofRealVec q) ν` (so the integral is pointwise
well-defined at every `x`). -/
def detIntegralLinearMap (l d : ℕ) {X : Fin l → Type*} {Y : Fin d → Type*}
    [∀ k, MeasurableSpace (X k)] [∀ j, MeasurableSpace (Y j)]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {ν : ∀ j, Measure (Y j)} [∀ j, SigmaFinite (ν j)]
    {p q : Fin d → ℝ} (hpq : ∀ j, (p j).HolderConjugate (q j))
    {r : Fin l → ℝ} (hr : ∀ k, 1 ≤ r k)
    {V : (∀ k, X k) × (∀ j, Y j) → ℝ}
    (hV : AEStronglyMeasurable V ((Measure.pi μ).prod (Measure.pi ν)))
    (hV_fin : eDetKernelNorm l d V (ofRealVec q) (ofRealVec r) ν μ < ∞)
    (hVx : ∀ x, MemAnisotropicLp d (fun y ↦ V (x, y)) (ofRealVec q) ν) :
    anisotropicLpSubmodule ℝ ℝ d (ofRealVec p)
      (one_le_ofRealVec (fun i ↦ (hpq i).lt.le)) ν →ₗ[ℝ]
      anisotropicLpSubmodule ℝ ℝ l (ofRealVec r) (one_le_ofRealVec hr) μ where
  toFun g := ⟨detIntegralOp d ν V g.1,
    (anisotropicNorm_detIntegralOp_le l d hpq hr hV hV_fin g.2).2.1⟩
  map_add' g₁ g₂ := by
    let _ : ∀ j : Fin d, ENNReal.HolderConjugate (ofRealVec p j) (ofRealVec q j) :=
      fun j ↦ holderConjugate_ofReal (hpq j)
    ext x
    exact detIntegralOp_add_right d ν ((hVx x).integrable_mul g₁.2) ((hVx x).integrable_mul g₂.2)
  map_smul' c g := by
    ext x
    simp only [RingHom.id_apply, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
      detIntegralOp_smul_right]

end DeterministicOperator

/-! ### 2. Random Linear Integral Operators, Majorant `θ_{p, r}(s)`, and Moment Bounds -/

section RandomOperator

/-- Random linear integral operator `U[g](x, ω) = ∫ y, K (x, y, ω) * g y ∂Measure.pi ν`
with random kernel `K : α × (∀ j, Y j) × Ω → ℝ`. -/
def randomIntegralOp (d : ℕ) {α Ω : Type*} {Y : Fin d → Type*} [∀ j, MeasurableSpace (Y j)]
    (ν : ∀ j, Measure (Y j)) (K : α × (∀ j, Y j) × Ω → ℝ) (g : (∀ j, Y j) → ℝ)
    (x : α) (ω : Ω) : ℝ :=
  ∫ y, K (x, y, ω) * g y ∂Measure.pi ν

theorem randomIntegralOp_def (d : ℕ) {α Ω : Type*} {Y : Fin d → Type*}
    [∀ j, MeasurableSpace (Y j)] (ν : ∀ j, Measure (Y j)) (K : α × (∀ j, Y j) × Ω → ℝ)
    (g : (∀ j, Y j) → ℝ) (x : α) (ω : Ω) :
    randomIntegralOp d ν K g x ω = ∫ y, K (x, y, ω) * g y ∂Measure.pi ν := rfl

theorem randomIntegralOp_eq_detIntegralOp (d : ℕ) {α Ω : Type*} {Y : Fin d → Type*}
    [∀ j, MeasurableSpace (Y j)] (ν : ∀ j, Measure (Y j)) (K : α × (∀ j, Y j) × Ω → ℝ)
    (g : (∀ j, Y j) → ℝ) (x : α) (ω : Ω) :
    randomIntegralOp d ν K g x ω = detIntegralOp d ν (fun xy ↦ K (xy.1, xy.2, ω)) g x := rfl

@[simp]
theorem randomIntegralOp_zero_right (d : ℕ) {α Ω : Type*} {Y : Fin d → Type*}
    [∀ j, MeasurableSpace (Y j)] (ν : ∀ j, Measure (Y j)) (K : α × (∀ j, Y j) × Ω → ℝ)
    (x : α) (ω : Ω) :
    randomIntegralOp d ν K 0 x ω = 0 := by
  simp [randomIntegralOp_def]

theorem randomIntegralOp_smul_right (d : ℕ) {α Ω : Type*} {Y : Fin d → Type*}
    [∀ j, MeasurableSpace (Y j)] (ν : ∀ j, Measure (Y j)) (K : α × (∀ j, Y j) × Ω → ℝ)
    (c : ℝ) (g : (∀ j, Y j) → ℝ) (x : α) (ω : Ω) :
    randomIntegralOp d ν K (c • g) x ω = c * randomIntegralOp d ν K g x ω :=
  detIntegralOp_smul_right d ν (fun xy ↦ K (xy.1, xy.2, ω)) c g x

/-- Operator exponent lower threshold `A := max (max_k r_k) (max_j q_j)`. -/
def operatorExpBound {l d : ℕ} [NeZero l] [NeZero d] (r : Fin l → ℝ) (q : Fin d → ℝ) : ℝ :=
  max (maxExp r) (maxExp q)

theorem operatorExpBound_def {l d : ℕ} [NeZero l] [NeZero d] (r : Fin l → ℝ) (q : Fin d → ℝ) :
    operatorExpBound r q = max (maxExp r) (maxExp q) := rfl

theorem le_operatorExpBound_left {l d : ℕ} [NeZero l] [NeZero d] (r : Fin l → ℝ) (q : Fin d → ℝ)
    (k : Fin l) : r k ≤ operatorExpBound r q :=
  (le_maxExp r k).trans (le_max_left _ _)

theorem le_operatorExpBound_right {l d : ℕ} [NeZero l] [NeZero d] (r : Fin l → ℝ) (q : Fin d → ℝ)
    (j : Fin d) : q j ≤ operatorExpBound r q :=
  (le_maxExp q j).trans (le_max_right _ _)

theorem one_le_operatorExpBound {l d : ℕ} [NeZero l] [NeZero d] {r : Fin l → ℝ} {q : Fin d → ℝ}
    (hr : ∀ k, 1 ≤ r k) : 1 ≤ operatorExpBound r q :=
  (hr 0).trans (le_operatorExpBound_left r q 0)

/-- Extended operator moment majorant `θ(s) = ‖ x ↦ ‖ y ↦ ‖K (x, y, ·)‖_{s, Ω} ‖_{q, Y} ‖_{r, X}`
in `ℝ≥0∞`. -/
def eOperatorMomentMajorant (l d : ℕ) {X : Fin l → Type*} {Y : Fin d → Type*} {Ω ε : Type*}
    [∀ k, MeasurableSpace (X k)] [∀ j, MeasurableSpace (Y j)] [MeasurableSpace Ω]
    [TopologicalSpace ε] [ENorm ε]
    (K : (∀ k, X k) × (∀ j, Y j) × Ω → ε) (q : Fin d → ℝ≥0∞) (r : Fin l → ℝ≥0∞)
    (ν : ∀ j, Measure (Y j)) (μ : ∀ k, Measure (X k)) (P : Measure Ω) (s : ℝ) : ℝ≥0∞ :=
  eAnisotropicNorm l (fun x ↦ eAnisotropicNorm d
    (fun y ↦ eLpNorm (fun ω ↦ K (x, y, ω)) (ENNReal.ofReal s) P) q ν) r μ

theorem eOperatorMomentMajorant_def (l d : ℕ) {X : Fin l → Type*} {Y : Fin d → Type*}
    {Ω ε : Type*} [∀ k, MeasurableSpace (X k)] [∀ j, MeasurableSpace (Y j)]
    [MeasurableSpace Ω] [TopologicalSpace ε] [ENorm ε]
    (K : (∀ k, X k) × (∀ j, Y j) × Ω → ε) (q : Fin d → ℝ≥0∞) (r : Fin l → ℝ≥0∞)
    (ν : ∀ j, Measure (Y j)) (μ : ∀ k, Measure (X k)) (P : Measure Ω) (s : ℝ) :
    eOperatorMomentMajorant l d K q r ν μ P s =
      eAnisotropicNorm l (fun x ↦ eAnisotropicNorm d
        (fun y ↦ eLpNorm (fun ω ↦ K (x, y, ω)) (ENNReal.ofReal s) P) q ν) r μ := rfl

/-- Real-valued operator moment majorant
`θ_{p, r}(s) = (eOperatorMomentMajorant l d K q r ν μ P s).toReal`. -/
def operatorMomentMajorant (l d : ℕ) {X : Fin l → Type*} {Y : Fin d → Type*} {Ω ε : Type*}
    [∀ k, MeasurableSpace (X k)] [∀ j, MeasurableSpace (Y j)] [MeasurableSpace Ω]
    [TopologicalSpace ε] [ENorm ε]
    (K : (∀ k, X k) × (∀ j, Y j) × Ω → ε) (q : Fin d → ℝ≥0∞) (r : Fin l → ℝ≥0∞)
    (ν : ∀ j, Measure (Y j)) (μ : ∀ k, Measure (X k)) (P : Measure Ω) (s : ℝ) : ℝ :=
  (eOperatorMomentMajorant l d K q r ν μ P s).toReal

theorem operatorMomentMajorant_def (l d : ℕ) {X : Fin l → Type*} {Y : Fin d → Type*}
    {Ω ε : Type*} [∀ k, MeasurableSpace (X k)] [∀ j, MeasurableSpace (Y j)]
    [MeasurableSpace Ω] [TopologicalSpace ε] [ENorm ε]
    (K : (∀ k, X k) × (∀ j, Y j) × Ω → ε) (q : Fin d → ℝ≥0∞) (r : Fin l → ℝ≥0∞)
    (ν : ∀ j, Measure (Y j)) (μ : ∀ k, Measure (X k)) (P : Measure Ω) (s : ℝ) :
    operatorMomentMajorant l d K q r ν μ P s =
      (eOperatorMomentMajorant l d K q r ν μ P s).toReal := rfl

@[simp]
theorem operatorMomentMajorant_nonneg (l d : ℕ) {X : Fin l → Type*} {Y : Fin d → Type*}
    {Ω ε : Type*} [∀ k, MeasurableSpace (X k)] [∀ j, MeasurableSpace (Y j)]
    [MeasurableSpace Ω] [TopologicalSpace ε] [ENorm ε]
    (K : (∀ k, X k) × (∀ j, Y j) × Ω → ε) (q : Fin d → ℝ≥0∞) (r : Fin l → ℝ≥0∞)
    (ν : ∀ j, Measure (Y j)) (μ : ∀ k, Measure (X k)) (P : Measure Ω) (s : ℝ) :
    0 ≤ operatorMomentMajorant l d K q r ν μ P s :=
  ENNReal.toReal_nonneg

@[simp]
theorem eOperatorMomentMajorant_enorm (l d : ℕ) {X : Fin l → Type*} {Y : Fin d → Type*}
    {Ω ε : Type*} [∀ k, MeasurableSpace (X k)] [∀ j, MeasurableSpace (Y j)]
    [MeasurableSpace Ω] [TopologicalSpace ε] [ContinuousENorm ε]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {ν : ∀ j, Measure (Y j)} [∀ j, SigmaFinite (ν j)] {P : Measure Ω} [SFinite P]
    {K : (∀ k, X k) × (∀ j, Y j) × Ω → ε}
    (hK : AEStronglyMeasurable K ((Measure.pi μ).prod ((Measure.pi ν).prod P)))
    (q : Fin d → ℝ≥0∞) (r : Fin l → ℝ≥0∞) (s : ℝ) :
    eOperatorMomentMajorant l d (fun w ↦ ‖K w‖ₑ) q r ν μ P s =
      eOperatorMomentMajorant l d K q r ν μ P s := by
  have hK_ass : AEStronglyMeasurable
      (fun w : ((∀ k, X k) × (∀ j, Y j)) × Ω ↦ K (w.1.1, w.1.2, w.2))
      (((Measure.pi μ).prod (Measure.pi ν)).prod P) :=
    hK.comp_measurePreserving
      (MeasureTheory.measurePreserving_prodAssoc (Measure.pi μ) (Measure.pi ν) P)
  have hxy : ∀ᵐ xy ∂((Measure.pi μ).prod (Measure.pi ν)),
      AEStronglyMeasurable (fun ω ↦ K (xy.1, xy.2, ω)) P := hK_ass.prodMk_left
  rw [eOperatorMomentMajorant_def, eOperatorMomentMajorant_def]
  refine eAnisotropicNorm_congr_ae l ?_ r
  filter_upwards [Measure.ae_ae_of_ae_prod hxy] with x hx
  refine eAnisotropicNorm_congr_ae d ?_ q
  filter_upwards [hx] with y hy
  exact eLpNorm_eNorm _ hy

theorem eOperatorMomentMajorant_mono_enorm_ae (l d : ℕ) {X : Fin l → Type*} {Y : Fin d → Type*}
    {Ω ε ε' : Type*} [∀ k, MeasurableSpace (X k)] [∀ j, MeasurableSpace (Y j)]
    [MeasurableSpace Ω] [TopologicalSpace ε] [ContinuousENorm ε]
    [TopologicalSpace ε'] [ENorm ε']
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {ν : ∀ j, Measure (Y j)} [∀ j, SigmaFinite (ν j)] {P : Measure Ω} [SFinite P]
    {K₁ : (∀ k, X k) × (∀ j, Y j) × Ω → ε} {K₂ : (∀ k, X k) × (∀ j, Y j) × Ω → ε'}
    (hK₁ : AEStronglyMeasurable K₁ ((Measure.pi μ).prod ((Measure.pi ν).prod P)))
    (hle : ∀ᵐ w ∂((Measure.pi μ).prod ((Measure.pi ν).prod P)), ‖K₁ w‖ₑ ≤ ‖K₂ w‖ₑ)
    (q : Fin d → ℝ≥0∞) (r : Fin l → ℝ≥0∞) (s : ℝ) :
    eOperatorMomentMajorant l d K₁ q r ν μ P s ≤
      eOperatorMomentMajorant l d K₂ q r ν μ P s := by
  have hK₁_ass : AEStronglyMeasurable
      (fun w : ((∀ k, X k) × (∀ j, Y j)) × Ω ↦ K₁ (w.1.1, w.1.2, w.2))
      (((Measure.pi μ).prod (Measure.pi ν)).prod P) :=
    hK₁.comp_measurePreserving (MeasureTheory.measurePreserving_prodAssoc _ _ _)
  have hle_ass : ∀ᵐ w ∂(((Measure.pi μ).prod (Measure.pi ν)).prod P),
      ‖K₁ (w.1.1, w.1.2, w.2)‖ₑ ≤ ‖K₂ (w.1.1, w.1.2, w.2)‖ₑ :=
    (MeasureTheory.measurePreserving_prodAssoc
      (Measure.pi μ) (Measure.pi ν) P).quasiMeasurePreserving.ae hle
  have h_eLp_meas_prod : AEStronglyMeasurable
      (fun xy : (∀ k, X k) × (∀ j, Y j) ↦
        eLpNorm (fun ω ↦ K₁ (xy.1, xy.2, ω)) (ENNReal.ofReal s) P)
      ((Measure.pi μ).prod (Measure.pi ν)) :=
    hK₁_ass.eLpNorm_prod_right
  have h_eLp_le : ∀ᵐ xy ∂((Measure.pi μ).prod (Measure.pi ν)),
      eLpNorm (fun ω ↦ K₁ (xy.1, xy.2, ω)) (ENNReal.ofReal s) P ≤
        eLpNorm (fun ω ↦ K₂ (xy.1, xy.2, ω)) (ENNReal.ofReal s) P := by
    filter_upwards [hK₁_ass.prodMk_left, Measure.ae_ae_of_ae_prod hle_ass] with xy hxy_m hxy_le
    exact eLpNorm_mono_eNorm_ae hxy_m hxy_le
  rw [eOperatorMomentMajorant_def, eOperatorMomentMajorant_def]
  refine eAnisotropicNorm_mono_enorm_ae l
    (aestronglyMeasurable_eAnisotropicNorm_prod_right d h_eLp_meas_prod q) ?_ r
  filter_upwards [h_eLp_meas_prod.prodMk_left, Measure.ae_ae_of_ae_prod h_eLp_le]
    with x hx_m hx_le
  simp only [eNorm_eq_self]
  exact eAnisotropicNorm_mono_enorm_ae d hx_m (by simpa only [eNorm_eq_self] using hx_le) q

/-- Identification of `operatorMomentMajorant` with the iterated real-valued norm
`‖ x ↦ ‖ y ↦ ‖K (x, y, ·)‖_{s, Ω} ‖_{q, Y} ‖_{r, X}` when finite and `q j ≠ 0`, `r k ≠ 0`.
-/
theorem operatorMomentMajorant_eq_anisotropicNorm_lpNorm (l d : ℕ) {X : Fin l → Type*}
    {Y : Fin d → Type*} {Ω ε : Type*} [∀ k, MeasurableSpace (X k)]
    [∀ j, MeasurableSpace (Y j)] [MeasurableSpace Ω]
    [TopologicalSpace ε] [ContinuousENorm ε]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {ν : ∀ j, Measure (Y j)} [∀ j, SigmaFinite (ν j)] {P : Measure Ω} [SFinite P]
    {K : (∀ k, X k) × (∀ j, Y j) × Ω → ε}
    (hK : AEStronglyMeasurable K ((Measure.pi μ).prod ((Measure.pi ν).prod P)))
    {q : Fin d → ℝ≥0∞} {r : Fin l → ℝ≥0∞}
    (hq0 : ∀ j, q j ≠ 0) (hr0 : ∀ k, r k ≠ 0) (s : ℝ)
    (hfin : eOperatorMomentMajorant l d K q r ν μ P s < ∞) :
    operatorMomentMajorant l d K q r ν μ P s =
      anisotropicNorm l (fun x ↦ anisotropicNorm d
        (fun y ↦ (eLpNorm (fun ω ↦ K (x, y, ω)) (ENNReal.ofReal s) P).toReal) q ν) r μ := by
  have hK_ass : AEStronglyMeasurable
      (fun w : ((∀ k, X k) × (∀ j, Y j)) × Ω ↦ K (w.1.1, w.1.2, w.2))
      (((Measure.pi μ).prod (Measure.pi ν)).prod P) :=
    hK.comp_measurePreserving (MeasureTheory.measurePreserving_prodAssoc _ _ _)
  have h_eLp_meas : AEStronglyMeasurable
      (fun xy : (∀ k, X k) × (∀ j, Y j) ↦
        eLpNorm (fun ω ↦ K (xy.1, xy.2, ω)) (ENNReal.ofReal s) P)
      ((Measure.pi μ).prod (Measure.pi ν)) :=
    hK_ass.eLpNorm_prod_right
  have h_out_meas := aestronglyMeasurable_eAnisotropicNorm_prod_right d h_eLp_meas q
  have hx_fin : ∀ᵐ x ∂Measure.pi μ,
      eAnisotropicNorm d
        (fun y ↦ eLpNorm (fun ω ↦ K (x, y, ω)) (ENNReal.ofReal s) P) q ν < ∞ :=
    ae_lt_top_of_eAnisotropicNorm_lt_top l h_out_meas.aemeasurable hr0 hfin
  have h_real_sec : (fun x ↦ anisotropicNorm d
      (fun y ↦ (eLpNorm (fun ω ↦ K (x, y, ω)) (ENNReal.ofReal s) P).toReal) q ν) =ᵐ[Measure.pi μ]
      fun x ↦ (eAnisotropicNorm d
        (fun y ↦ eLpNorm (fun ω ↦ K (x, y, ω)) (ENNReal.ofReal s) P) q ν).toReal := by
    filter_upwards [h_eLp_meas.prodMk_left, hx_fin] with x hxm hxfin
    have hy_fin : ∀ᵐ y ∂Measure.pi ν,
        eLpNorm (fun ω ↦ K (x, y, ω)) (ENNReal.ofReal s) P < ∞ :=
      ae_lt_top_of_eAnisotropicNorm_lt_top d hxm.aemeasurable hq0 hxfin
    rw [anisotropicNorm_def, ← eAnisotropicNorm_enorm d _ q ν]
    congr 1
    refine eAnisotropicNorm_congr_ae d ?_ q
    filter_upwards [hy_fin] with y hy
    simp [Real.eNorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hy.ne]
  have h_inner_eq : eAnisotropicNorm l (fun x ↦ anisotropicNorm d
      (fun y ↦ (eLpNorm (fun ω ↦ K (x, y, ω)) (ENNReal.ofReal s) P).toReal) q ν) r μ =
      eOperatorMomentMajorant l d K q r ν μ P s := by
    rw [eAnisotropicNorm_congr_ae l h_real_sec r, ← eAnisotropicNorm_enorm l _ r μ,
      eOperatorMomentMajorant_def]
    refine eAnisotropicNorm_congr_ae l ?_ r
    filter_upwards [hx_fin] with x hx
    simp only [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hx.ne]
  rw [operatorMomentMajorant_def, anisotropicNorm_def, h_inner_eq]

/-- **Kernel Permutation Inequality**: for `[NeZero l] [NeZero d]`, `∀ k, 1 ≤ r k`,
`∀ j, 1 ≤ q j`, and `operatorExpBound r q ≤ s`,
`‖ ω ↦ eDetKernelNorm l d (fun xy ↦ K (xy.1, xy.2, ω)) q r ν μ ‖_{s, Ω} ≤
 eOperatorMomentMajorant l d K q r ν μ P s`. -/
theorem eLpNorm_eDetKernelNorm_le_eOperatorMomentMajorant (l d : ℕ) [NeZero l] [NeZero d]
    {X : Fin l → Type*} {Y : Fin d → Type*} {Ω ε : Type*}
    [∀ k, MeasurableSpace (X k)] [∀ j, MeasurableSpace (Y j)] [MeasurableSpace Ω]
    [TopologicalSpace ε] [ContinuousENorm ε]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {ν : ∀ j, Measure (Y j)} [∀ j, SigmaFinite (ν j)] {P : Measure Ω} [SFinite P]
    {K : (∀ k, X k) × (∀ j, Y j) × Ω → ε}
    (hK : AEStronglyMeasurable K ((Measure.pi μ).prod ((Measure.pi ν).prod P)))
    {q : Fin d → ℝ} {r : Fin l → ℝ} {s : ℝ}
    (hqr : operatorExpBound r q ≤ s) :
    eLpNorm (fun ω ↦ eDetKernelNorm l d (fun xy ↦ K (xy.1, xy.2, ω))
        (ofRealVec q) (ofRealVec r) ν μ) (ENNReal.ofReal s) P ≤
      eOperatorMomentMajorant l d K (ofRealVec q) (ofRealVec r) ν μ P s := by
  have hs_r : ∀ k, (ofRealVec r) k ≤ ENNReal.ofReal s := fun k ↦
    ENNReal.ofReal_le_ofReal ((le_operatorExpBound_left r q k).trans hqr)
  have hs_q : ∀ j, (ofRealVec q) j ≤ ENNReal.ofReal s := fun j ↦
    ENNReal.ofReal_le_ofReal ((le_operatorExpBound_right r q j).trans hqr)
  have hK_swap : AEStronglyMeasurable
      (fun w : (∀ j, Y j) × ((∀ k, X k) × Ω) ↦ K (w.2.1, w.1, w.2.2))
      ((Measure.pi ν).prod ((Measure.pi μ).prod P)) := by
    have hmp := (MeasureTheory.measurePreserving_prodAssoc (Measure.pi μ) (Measure.pi ν) P).comp
      (((Measure.measurePreserving_swap (μ := Measure.pi ν) (ν := Measure.pi μ)).prod
        (MeasurePreserving.id P)).comp
        (MeasureTheory.measurePreserving_prodAssoc (Measure.pi ν) (Measure.pi μ) P).symm)
    exact hK.comp_measurePreserving hmp
  have h_inner_meas : AEStronglyMeasurable
      (fun w : (∀ k, X k) × Ω ↦ eAnisotropicNorm d (fun y ↦ K (w.1, y, w.2)) (ofRealVec q) ν)
      ((Measure.pi μ).prod P) :=
    aestronglyMeasurable_eAnisotropicNorm_prod_left d hK_swap (ofRealVec q)
  have hstep1 : eLpNorm (fun ω ↦ eDetKernelNorm l d (fun xy ↦ K (xy.1, xy.2, ω))
        (ofRealVec q) (ofRealVec r) ν μ) (ENNReal.ofReal s) P ≤
      eAnisotropicNorm l (fun x ↦ eLpNorm
        (fun ω ↦ eAnisotropicNorm d (fun y ↦ K (x, y, ω)) (ofRealVec q) ν)
        (ENNReal.ofReal s) P) (ofRealVec r) μ := by
    simpa only [eDetKernelNorm_def] using
      eLpNorm_eAnisotropicNorm_le l h_inner_meas hs_r
  have hstep2 : eAnisotropicNorm l (fun x ↦ eLpNorm
        (fun ω ↦ eAnisotropicNorm d (fun y ↦ K (x, y, ω)) (ofRealVec q) ν)
        (ENNReal.ofReal s) P) (ofRealVec r) μ ≤
      eOperatorMomentMajorant l d K (ofRealVec q) (ofRealVec r) ν μ P s := by
    rw [eOperatorMomentMajorant_def]
    refine eAnisotropicNorm_mono_enorm_ae l h_inner_meas.eLpNorm_prod_right ?_ (ofRealVec r)
    filter_upwards [hK.prodMk_left] with x hx
    simp only [eNorm_eq_self]
    exact eLpNorm_eAnisotropicNorm_le d hx hs_q
  exact hstep1.trans hstep2

/-- **Almost-Sure Operator Finiteness & Pathwise Kantorovich–Akilov Bound**:
When `eOperatorMomentMajorant l d K (ofRealVec q) (ofRealVec r) ν μ P s < ∞` for some
`s ≥ operatorExpBound r q` (with `[NeZero l] [NeZero d]`, `∀ j, (p j).HolderConjugate (q j)`,
`∀ k, 1 ≤ r k`), almost every `ω ∈ Ω` has finite deterministic kernel norm and realizes `U(ω)`
as a bounded operator `L(p, Y) → L(r, X)` simultaneously for ALL `g ∈ L(p, Y)`:
`‖randomIntegralOp d ν K g · ω‖_{r, X} ≤ detKernelNorm(K(·, ·, ω)) * ‖g‖_{p, Y}`. -/
theorem ae_memAnisotropicLp_randomIntegralOp (l d : ℕ) [NeZero l] [NeZero d]
    {X : Fin l → Type*} {Y : Fin d → Type*} {Ω : Type*}
    [∀ k, MeasurableSpace (X k)] [∀ j, MeasurableSpace (Y j)] [MeasurableSpace Ω]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {ν : ∀ j, Measure (Y j)} [∀ j, SigmaFinite (ν j)] {P : Measure Ω} [SFinite P]
    {p q : Fin d → ℝ} (hpq : ∀ j, (p j).HolderConjugate (q j))
    {r : Fin l → ℝ} (hr : ∀ k, 1 ≤ r k)
    {K : (∀ k, X k) × (∀ j, Y j) × Ω → ℝ}
    (hK : AEStronglyMeasurable K ((Measure.pi μ).prod ((Measure.pi ν).prod P)))
    {s : ℝ} (hqr : operatorExpBound r q ≤ s)
    (hθ : eOperatorMomentMajorant l d K (ofRealVec q) (ofRealVec r) ν μ P s < ∞) :
    ∀ᵐ ω ∂P, eDetKernelNorm l d (fun xy ↦ K (xy.1, xy.2, ω)) (ofRealVec q) (ofRealVec r) ν μ < ∞ ∧
      ∀ g : (∀ j, Y j) → ℝ, MemAnisotropicLp d g (ofRealVec p) ν →
        (∀ᵐ x ∂Measure.pi μ, Integrable (fun y ↦ K (x, y, ω) * g y) (Measure.pi ν)) ∧
        MemAnisotropicLp l (fun x ↦ randomIntegralOp d ν K g x ω) (ofRealVec r) μ ∧
        anisotropicNorm l (fun x ↦ randomIntegralOp d ν K g x ω) (ofRealVec r) μ ≤
          detKernelNorm l d (fun xy ↦ K (xy.1, xy.2, ω)) (ofRealVec q) (ofRealVec r) ν μ *
            anisotropicNorm d g (ofRealVec p) ν := by
  have hK_ass : AEStronglyMeasurable
      (fun w : Ω × ((∀ k, X k) × (∀ j, Y j)) ↦ K (w.2.1, w.2.2, w.1))
      (P.prod ((Measure.pi μ).prod (Measure.pi ν))) := by
    have hmp := (MeasureTheory.measurePreserving_prodAssoc (Measure.pi μ) (Measure.pi ν) P).comp
      (Measure.measurePreserving_swap (μ := P) (ν := (Measure.pi μ).prod (Measure.pi ν)))
    exact hK.comp_measurePreserving hmp
  have hK_ω : ∀ᵐ ω ∂P, AEStronglyMeasurable (fun xy ↦ K (xy.1, xy.2, ω))
      ((Measure.pi μ).prod (Measure.pi ν)) :=
    hK_ass.prodMk_left
  have hs_pos : 0 < s := (zero_lt_one.trans_le (one_le_operatorExpBound hr)).trans_le hqr
  have h_eLp_lt : eLpNorm (fun ω ↦ eDetKernelNorm l d (fun xy ↦ K (xy.1, xy.2, ω))
        (ofRealVec q) (ofRealVec r) ν μ) (ENNReal.ofReal s) P < ∞ :=
    (eLpNorm_eDetKernelNorm_le_eOperatorMomentMajorant l d hK hqr).trans_lt hθ
  have h_ω_fin : ∀ᵐ ω ∂P,
      eDetKernelNorm l d (fun xy ↦ K (xy.1, xy.2, ω)) (ofRealVec q) (ofRealVec r) ν μ < ∞ :=
    TauCeti.ae_lt_top_of_eLpNorm_ne_top (ENNReal.ofReal_pos.mpr hs_pos).ne' h_eLp_lt.ne
  filter_upwards [hK_ω, h_ω_fin] with ω hKω hω_fin
  refine ⟨hω_fin, fun g hg ↦ ?_⟩
  exact anisotropicNorm_detIntegralOp_le l d hpq hr hKω hω_fin hg

/-- **Extended Operator Moment Bound**: unconditional `ℝ≥0∞` bound
`‖ ω ↦ ‖U[g](·, ω)‖_{r, X} ‖_{s, Ω} ≤ eOperatorMomentMajorant * ‖g‖_{p, Y}`
for any `AEStronglyMeasurable g (Measure.pi ν)` and `operatorExpBound r q ≤ s`. -/
theorem eLpNorm_eAnisotropicNorm_randomIntegralOp_le (l d : ℕ) [NeZero l] [NeZero d]
    {X : Fin l → Type*} {Y : Fin d → Type*} {Ω : Type*}
    [∀ k, MeasurableSpace (X k)] [∀ j, MeasurableSpace (Y j)] [MeasurableSpace Ω]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {ν : ∀ j, Measure (Y j)} [∀ j, SigmaFinite (ν j)] {P : Measure Ω} [SFinite P]
    {p q : Fin d → ℝ} (hpq : ∀ j, (p j).HolderConjugate (q j))
    {r : Fin l → ℝ}
    {K : (∀ k, X k) × (∀ j, Y j) × Ω → ℝ}
    (hK : AEStronglyMeasurable K ((Measure.pi μ).prod ((Measure.pi ν).prod P)))
    {g : (∀ j, Y j) → ℝ} (hg : AEStronglyMeasurable g (Measure.pi ν))
    {s : ℝ} (hqr : operatorExpBound r q ≤ s) :
    eLpNorm (fun ω ↦ eAnisotropicNorm l (fun x ↦ randomIntegralOp d ν K g x ω)
        (ofRealVec r) μ) (ENNReal.ofReal s) P ≤
      eOperatorMomentMajorant l d K (ofRealVec q) (ofRealVec r) ν μ P s *
        eAnisotropicNorm d g (ofRealVec p) ν := by
  have hK_ass : AEStronglyMeasurable
      (fun w : Ω × ((∀ k, X k) × (∀ j, Y j)) ↦ K (w.2.1, w.2.2, w.1))
      (P.prod ((Measure.pi μ).prod (Measure.pi ν))) := by
    have hmp := (MeasureTheory.measurePreserving_prodAssoc (Measure.pi μ) (Measure.pi ν) P).comp
      (Measure.measurePreserving_swap (μ := P) (ν := (Measure.pi μ).prod (Measure.pi ν)))
    exact hK.comp_measurePreserving hmp
  have hK_swap_ω : AEStronglyMeasurable
      (fun w : ((∀ k, X k) × Ω) × (∀ j, Y j) ↦ K (w.1.1, w.2, w.1.2))
      (((Measure.pi μ).prod P).prod (Measure.pi ν)) := by
    have hmp := (((MeasurePreserving.id (Measure.pi μ)).prod
        (Measure.measurePreserving_swap (μ := P) (ν := Measure.pi ν))).comp
      (MeasureTheory.measurePreserving_prodAssoc (Measure.pi μ) P (Measure.pi ν)))
    exact hK.comp_measurePreserving hmp
  have hKg_prod : AEStronglyMeasurable
      (fun w : ((∀ k, X k) × Ω) × (∀ j, Y j) ↦ K (w.1.1, w.2, w.1.2) * g w.2)
      (((Measure.pi μ).prod P).prod (Measure.pi ν)) :=
    hK_swap_ω.mul (hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hU_meas_prod : AEStronglyMeasurable
      (fun w : (∀ k, X k) × Ω ↦ randomIntegralOp d ν K g w.1 w.2)
      ((Measure.pi μ).prod P) :=
    hKg_prod.integral_prod_right'
  have hU_meas_ω : AEStronglyMeasurable
      (fun ω ↦ eAnisotropicNorm l (fun x ↦ randomIntegralOp d ν K g x ω) (ofRealVec r) μ) P :=
    aestronglyMeasurable_eAnisotropicNorm_prod_left l hU_meas_prod (ofRealVec r)
  have h_ae_bound : ∀ᵐ ω ∂P,
      ‖eAnisotropicNorm l (fun x ↦ randomIntegralOp d ν K g x ω) (ofRealVec r) μ‖ₑ ≤
        eAnisotropicNorm d g (ofRealVec p) ν *
          ‖eDetKernelNorm l d (fun xy ↦ K (xy.1, xy.2, ω)) (ofRealVec q) (ofRealVec r) ν μ‖ₑ := by
    filter_upwards [hK_ass.prodMk_left] with ω hKω
    simp only [eNorm_eq_self]
    exact (eAnisotropicNorm_detIntegralOp_le_ofReal l d hpq (ofRealVec r) hKω hg).trans
      (mul_comm _ _).le
  calc eLpNorm (fun ω ↦ eAnisotropicNorm l (fun x ↦ randomIntegralOp d ν K g x ω)
          (ofRealVec r) μ) (ENNReal.ofReal s) P
      ≤ eAnisotropicNorm d g (ofRealVec p) ν *
          eLpNorm (fun ω ↦ eDetKernelNorm l d (fun xy ↦ K (xy.1, xy.2, ω))
            (ofRealVec q) (ofRealVec r) ν μ) (ENNReal.ofReal s) P :=
        eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' (ENNReal.ofReal s) hU_meas_ω h_ae_bound
    _ ≤ eAnisotropicNorm d g (ofRealVec p) ν *
          eOperatorMomentMajorant l d K (ofRealVec q) (ofRealVec r) ν μ P s :=
        mul_le_mul_right (eLpNorm_eDetKernelNorm_le_eOperatorMomentMajorant l d hK hqr) _
    _ = eOperatorMomentMajorant l d K (ofRealVec q) (ofRealVec r) ν μ P s *
          eAnisotropicNorm d g (ofRealVec p) ν := mul_comm _ _

/-- **Operator Moment Bound**: for `[NeZero l] [NeZero d]`,
`∀ j, (p j).HolderConjugate (q j)`, `operatorExpBound r q ≤ s`,
`eOperatorMomentMajorant l d K (ofRealVec q) (ofRealVec r) ν μ P s < ∞`, and `g ∈ L(p, Y)`:
1) `ω ↦ ‖U[g](·, ω)‖_{r, X}` belongs to `MemLp · (ENNReal.ofReal s) P`, and
2) `lpNorm (fun ω ↦ anisotropicNorm l (fun x ↦ randomIntegralOp d ν K g x ω) (ofRealVec r) μ)
     (ENNReal.ofReal s) P ≤
   operatorMomentMajorant l d K (ofRealVec q) (ofRealVec r) ν μ P s *
     anisotropicNorm d g (ofRealVec p) ν`. -/
theorem lpNorm_anisotropicNorm_randomIntegralOp_le (l d : ℕ) [NeZero l] [NeZero d]
    {X : Fin l → Type*} {Y : Fin d → Type*} {Ω : Type*}
    [∀ k, MeasurableSpace (X k)] [∀ j, MeasurableSpace (Y j)] [MeasurableSpace Ω]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {ν : ∀ j, Measure (Y j)} [∀ j, SigmaFinite (ν j)] {P : Measure Ω} [SFinite P]
    {p q : Fin d → ℝ} (hpq : ∀ j, (p j).HolderConjugate (q j))
    {r : Fin l → ℝ}
    {K : (∀ k, X k) × (∀ j, Y j) × Ω → ℝ}
    (hK : AEStronglyMeasurable K ((Measure.pi μ).prod ((Measure.pi ν).prod P)))
    {g : (∀ j, Y j) → ℝ} (hg : MemAnisotropicLp d g (ofRealVec p) ν)
    {s : ℝ} (hqr : operatorExpBound r q ≤ s)
    (hθ : eOperatorMomentMajorant l d K (ofRealVec q) (ofRealVec r) ν μ P s < ∞) :
    MemLp (fun ω ↦ anisotropicNorm l (fun x ↦ randomIntegralOp d ν K g x ω) (ofRealVec r) μ)
        (ENNReal.ofReal s) P ∧
      lpNorm (fun ω ↦ anisotropicNorm l (fun x ↦ randomIntegralOp d ν K g x ω) (ofRealVec r) μ)
        (ENNReal.ofReal s) P ≤
          operatorMomentMajorant l d K (ofRealVec q) (ofRealVec r) ν μ P s *
            anisotropicNorm d g (ofRealVec p) ν := by
  have hK_swap_ω : AEStronglyMeasurable
      (fun w : ((∀ k, X k) × Ω) × (∀ j, Y j) ↦ K (w.1.1, w.2, w.1.2))
      (((Measure.pi μ).prod P).prod (Measure.pi ν)) := by
    have hmp := (((MeasurePreserving.id (Measure.pi μ)).prod
        (Measure.measurePreserving_swap (μ := P) (ν := Measure.pi ν))).comp
      (MeasureTheory.measurePreserving_prodAssoc (Measure.pi μ) P (Measure.pi ν)))
    exact hK.comp_measurePreserving hmp
  have hKg_prod : AEStronglyMeasurable
      (fun w : ((∀ k, X k) × Ω) × (∀ j, Y j) ↦ K (w.1.1, w.2, w.1.2) * g w.2)
      (((Measure.pi μ).prod P).prod (Measure.pi ν)) :=
    hK_swap_ω.mul (hg.1.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
  have hU_meas_prod : AEStronglyMeasurable
      (fun w : (∀ k, X k) × Ω ↦ randomIntegralOp d ν K g w.1 w.2)
      ((Measure.pi μ).prod P) :=
    hKg_prod.integral_prod_right'
  have h_real_meas : AEStronglyMeasurable
      (fun ω ↦ anisotropicNorm l (fun x ↦ randomIntegralOp d ν K g x ω) (ofRealVec r) μ) P :=
    aestronglyMeasurable_anisotropicNorm_prod_left l hU_meas_prod (ofRealVec r)
  have h_le_e : eLpNorm
      (fun ω ↦ anisotropicNorm l (fun x ↦ randomIntegralOp d ν K g x ω) (ofRealVec r) μ)
      (ENNReal.ofReal s) P ≤
      eLpNorm (fun ω ↦ eAnisotropicNorm l (fun x ↦ randomIntegralOp d ν K g x ω) (ofRealVec r) μ)
        (ENNReal.ofReal s) P := by
    refine eLpNorm_mono_eNorm h_real_meas fun ω ↦ ?_
    simp [anisotropicNorm_def, Real.eNorm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal_le]
  have h_chain := h_le_e.trans
    (eLpNorm_eAnisotropicNorm_randomIntegralOp_le l d hpq hK hg.1 hqr)
  have hfin : eLpNorm
      (fun ω ↦ anisotropicNorm l (fun x ↦ randomIntegralOp d ν K g x ω) (ofRealVec r) μ)
      (ENNReal.ofReal s) P < ∞ :=
    h_chain.trans_lt (ENNReal.mul_lt_top hθ hg.2)
  refine ⟨hfin, ?_⟩
  change (eLpNorm _ (ENNReal.ofReal s) P).toReal ≤ _
  rw [operatorMomentMajorant_def, anisotropicNorm_def, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hθ.ne hg.2.ne) h_chain

end RandomOperator

/-! ### 3. Example 3.1: Factorized Random Kernel Majorants -/

section Example3_1

/-- **Factorized Random Kernel Majorant (a.e. form)**: if
`∀ᵐ w, |K w| ≤ K₀ (w.1, w.2.1) * τ w.2.2` with finite `K₀` norm and
`MemLp τ (ENNReal.ofReal s) P` on `(a, b)`, then `eOperatorMomentMajorant < ∞` and
`operatorMomentMajorant l d K (ofRealVec q) (ofRealVec r) ν μ P s ≤
 detKernelNorm l d K₀ (ofRealVec q) (ofRealVec r) ν μ * lpNorm τ (ENNReal.ofReal s) P`. -/
theorem operatorMomentMajorant_le_of_factorization_ae (l d : ℕ) {X : Fin l → Type*}
    {Y : Fin d → Type*} {Ω : Type*}
    [∀ k, MeasurableSpace (X k)] [∀ j, MeasurableSpace (Y j)] [MeasurableSpace Ω]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {ν : ∀ j, Measure (Y j)} [∀ j, SigmaFinite (ν j)] {P : Measure Ω} [SFinite P]
    {q : Fin d → ℝ} {r : Fin l → ℝ}
    {K : (∀ k, X k) × (∀ j, Y j) × Ω → ℝ}
    (hK : AEStronglyMeasurable K ((Measure.pi μ).prod ((Measure.pi ν).prod P)))
    {K₀ : (∀ k, X k) × (∀ j, Y j) → ℝ}
    (hK₀_meas : AEStronglyMeasurable K₀ ((Measure.pi μ).prod (Measure.pi ν)))
    (hK₀_fin : eDetKernelNorm l d K₀ (ofRealVec q) (ofRealVec r) ν μ < ∞)
    {τ : Ω → ℝ}
    (hle : ∀ᵐ w ∂((Measure.pi μ).prod ((Measure.pi ν).prod P)),
      |K w| ≤ K₀ (w.1, w.2.1) * τ w.2.2)
    {a : ℝ} {b : EReal}
    (hτ_mem : ∀ s : ℝ, a < s → (s : EReal) < b → MemLp τ (ENNReal.ofReal s) P)
    {s : ℝ} (has : a < s) (hsb : (s : EReal) < b) :
    eOperatorMomentMajorant l d K (ofRealVec q) (ofRealVec r) ν μ P s < ∞ ∧
      operatorMomentMajorant l d K (ofRealVec q) (ofRealVec r) ν μ P s ≤
        detKernelNorm l d K₀ (ofRealVec q) (ofRealVec r) ν μ *
          lpNorm τ (ENNReal.ofReal s) P := by
  have h_le_e : eOperatorMomentMajorant l d K (ofRealVec q) (ofRealVec r) ν μ P s ≤
      eOperatorMomentMajorant l d (fun w ↦ K₀ (w.1, w.2.1) * τ w.2.2)
        (ofRealVec q) (ofRealVec r) ν μ P s := by
    refine eOperatorMomentMajorant_mono_enorm_ae l d hK ?_ (ofRealVec q) (ofRealVec r) s
    filter_upwards [hle] with w hw
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hw.trans (le_abs_self _))
  have h_eq : eOperatorMomentMajorant l d (fun w ↦ K₀ (w.1, w.2.1) * τ w.2.2)
        (ofRealVec q) (ofRealVec r) ν μ P s =
      eLpNorm τ (ENNReal.ofReal s) P * eDetKernelNorm l d K₀ (ofRealVec q) (ofRealVec r) ν μ := by
    rw [eOperatorMomentMajorant_def, eDetKernelNorm_def]
    have hsec1 : ∀ x : ∀ k, X k, ∀ y : ∀ j, Y j,
        eLpNorm (fun ω ↦ K₀ (x, y) * τ ω) (ENNReal.ofReal s) P =
          eLpNorm τ (ENNReal.ofReal s) P * ‖K₀ (x, y)‖ₑ := fun x y ↦ by
      change eLpNorm (K₀ (x, y) • τ) (ENNReal.ofReal s) P = _
      rw [eLpNorm_const_smul, mul_comm]
    simp_rw [hsec1]
    have h_ae_x : (fun x ↦ eAnisotropicNorm d
          (fun y ↦ eLpNorm τ (ENNReal.ofReal s) P * ‖K₀ (x, y)‖ₑ) (ofRealVec q) ν) =ᵐ[Measure.pi μ]
        fun x ↦ eLpNorm τ (ENNReal.ofReal s) P * eAnisotropicNorm d (fun y ↦ K₀ (x, y))
          (ofRealVec q) ν := by
      filter_upwards [hK₀_meas.prodMk_left] with x hx
      rw [eAnisotropicNorm_ennreal_const_mul d (eLpNorm τ (ENNReal.ofReal s) P)
        hx.eNorm.aestronglyMeasurable (ofRealVec q), eAnisotropicNorm_enorm]
    rw [eAnisotropicNorm_congr_ae l h_ae_x (ofRealVec r),
      eAnisotropicNorm_ennreal_const_mul l (eLpNorm τ (ENNReal.ofReal s) P)
        (aestronglyMeasurable_eAnisotropicNorm_prod_right d hK₀_meas (ofRealVec q)) (ofRealVec r)]
  have hτ_lt : eLpNorm τ (ENNReal.ofReal s) P < ∞ := (hτ_mem s has hsb).eLpNorm_lt_top
  have hfin : eOperatorMomentMajorant l d K (ofRealVec q) (ofRealVec r) ν μ P s < ∞ :=
    (h_le_e.trans_eq h_eq).trans_lt (ENNReal.mul_lt_top hτ_lt hK₀_fin)
  refine ⟨hfin, ?_⟩
  rw [operatorMomentMajorant_def, detKernelNorm_def, lpNorm, ← ENNReal.toReal_mul, mul_comm]
  exact ENNReal.toReal_mono (ENNReal.mul_ne_top hτ_lt.ne hK₀_fin.ne) (h_le_e.trans_eq h_eq)

/-- **Factorized Random Kernel Majorant (pointwise form)**:
If `∀ x y ω, |K (x, y, ω)| ≤ K₀ (x, y) * τ ω` with finite `K₀` norm and
`MemLp τ (ENNReal.ofReal s) P` on `(a, b)`, then
`θ_{p, r}(s) ≤ detKernelNorm(K₀) * ‖τ‖_{s, Ω}`. -/
theorem operatorMomentMajorant_le_of_factorization (l d : ℕ) {X : Fin l → Type*}
    {Y : Fin d → Type*} {Ω : Type*}
    [∀ k, MeasurableSpace (X k)] [∀ j, MeasurableSpace (Y j)] [MeasurableSpace Ω]
    {μ : ∀ k, Measure (X k)} [∀ k, SigmaFinite (μ k)]
    {ν : ∀ j, Measure (Y j)} [∀ j, SigmaFinite (ν j)] {P : Measure Ω} [SFinite P]
    {q : Fin d → ℝ} {r : Fin l → ℝ}
    {K : (∀ k, X k) × (∀ j, Y j) × Ω → ℝ}
    (hK : AEStronglyMeasurable K ((Measure.pi μ).prod ((Measure.pi ν).prod P)))
    {K₀ : (∀ k, X k) × (∀ j, Y j) → ℝ}
    (hK₀_meas : AEStronglyMeasurable K₀ ((Measure.pi μ).prod (Measure.pi ν)))
    (hK₀_fin : eDetKernelNorm l d K₀ (ofRealVec q) (ofRealVec r) ν μ < ∞)
    {τ : Ω → ℝ}
    (hle : ∀ x y ω, |K (x, y, ω)| ≤ K₀ (x, y) * τ ω)
    {a : ℝ} {b : EReal}
    (hτ_mem : ∀ s : ℝ, a < s → (s : EReal) < b → MemLp τ (ENNReal.ofReal s) P)
    {s : ℝ} (has : a < s) (hsb : (s : EReal) < b) :
    eOperatorMomentMajorant l d K (ofRealVec q) (ofRealVec r) ν μ P s < ∞ ∧
      operatorMomentMajorant l d K (ofRealVec q) (ofRealVec r) ν μ P s ≤
        detKernelNorm l d K₀ (ofRealVec q) (ofRealVec r) ν μ *
          lpNorm τ (ENNReal.ofReal s) P :=
  operatorMomentMajorant_le_of_factorization_ae l d hK hK₀_meas hK₀_fin
    (ae_of_all _ fun w ↦ hle w.1 w.2.1 w.2.2) hτ_mem has hsb

end Example3_1

end Papers.arxiv_2110_03430
end
